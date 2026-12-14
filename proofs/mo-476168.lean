/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit c6612b9d43560d2c89c70af38ebc29545ad50cd0).
Proof from @shalunov (PR #256469, commit 3b87b040000d11805adebe2d48006a5cdf1f9818).
Source: https://github.com/lefttosolve2/open-math-agents/blob/3b87b040000d11805adebe2d48006a5cdf1f9818/proofs/mo-476168.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_476168

/-!
# Anticoncentration for a Gaussian walk on the line

The periodized transition has a stationary law. Its occupation measure, integrated
over Gaussian variance, has vanishing nonconstant Fourier coefficients. Comparison
with five unit Gaussian steps gives bounds uniform in the period. Passing to the
line yields a stationary density between 1/1152 and 36.

Both time directions dominate a common Gaussian transition. Its Fourier multiplier
controls the Jensen loss in a Nash estimate. Pairing the two evolutions after the
actual first step gives the interval bound asked by Sudharsan Rajendiran
(https://mathoverflow.net/questions/476168). The innovation-to-transition
argument is reused from https://github.com/lefttosolve2/open-math-agents/pull/255135.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GaussianPass

noncomputable def variance (s : ℝ) : ℝ≥0 := ⟨s^2, sq_nonneg s⟩

theorem measurable_variance : Measurable variance :=
  by
  unfold variance
  fun_prop

noncomputable def advance (σ : ℝ → ℝ) (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod (gaussianReal 0 1)).map (fun z : ℝ × ℝ => z.1 + σ z.1 * z.2)

theorem affine_gaussian (x s : ℝ) :
    (gaussianReal 0 1).map (fun z => x + s * z) = gaussianReal x (variance s) := by
  change (gaussianReal 0 1).map ((x + ·) ∘ (s * ·)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp only [mul_zero, zero_add, mul_one]
  rfl

theorem advance_apply {σ : ℝ → ℝ} (hσ : Measurable σ)
    (μ : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    advance σ μ s = ∫⁻ x, gaussianReal x (variance (σ x)) s ∂μ := by
  have hm : Measurable (fun z : ℝ × ℝ => z.1 + σ z.1 * z.2) := by fun_prop
  rw [advance, Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  apply lintegral_congr
  intro x
  rw [← affine_gaussian, Measure.map_apply (by fun_prop) hs]
  rfl

theorem advance_dirac {σ : ℝ → ℝ} (hσ : Measurable σ) (x : ℝ) :
    advance σ (Measure.dirac x) = gaussianReal x (variance (σ x)) := by
  rw [advance, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  exact affine_gaussian x (σ x)

theorem advance_withDensity {σ : ℝ → ℝ} (hσ : Measurable σ) (hn : ∀ x, σ x ≠ 0)
    (μ : Measure ℝ) [SFinite μ] :
    advance σ μ = volume.withDensity (fun y => ∫⁻ x, gaussianPDF x (variance (σ x)) y ∂μ) := by
  ext s hs
  have hv (x : ℝ) : variance (σ x) ≠ 0 := by
    intro h
    have he := congrArg NNReal.toReal h
    change (σ x)^2 = 0 at he
    exact (pow_ne_zero 2 (hn x)) he
  rw [advance_apply hσ μ hs, withDensity_apply _ hs]
  simp_rw [gaussianReal_apply _ (hv _)]
  apply lintegral_lintegral_swap
  apply Measurable.aemeasurable
  exact measurable_uncurry_gaussianPDF.comp
    (measurable_fst.prodMk (((measurable_variance.comp hσ).comp measurable_fst).prodMk measurable_snd))

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GaussianPass

/-- Arbitrary Borel volatility in the target supplies a variance in [1,4]. -/
theorem variance_properties {σ : ℝ → ℝ} (hσ : Measurable σ) (hr : ∀ x, σ x ∈ Icc 1 2) :
    Measurable (variance ∘ σ) ∧ (∀ x, variance (σ x) ∈ Icc 1 4) ∧
      (∀ x, σ x ≠ 0) := by
  refine ⟨measurable_variance.comp hσ, fun x ↦ ?_, fun x ↦ (zero_lt_one.trans_le (hr x).1).ne'⟩
  change 1 ≤ (σ x)^2 ∧ (σ x)^2 ≤ 4
  have lb := (hr x).1
  have ub := (hr x).2
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr lb) (show 0 ≤ σ x + 1 by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ub) (show 0 ≤ 2 + σ x by linarith)]

/-- Integrating pointwise density bounds compares the entire measures. -/
theorem invariant_measure_bounds {m M : ℝ} {ρ : ℝ → ℝ} (h : ∀ x, ρ x ∈ Icc m M) :
    let η := (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (ρ x))
    ENNReal.ofReal m • volume ≤ η ∧ η ≤ ENNReal.ofReal M • volume := by
  dsimp only
  constructor
  · rw [← withDensity_const (ENNReal.ofReal m)]
    exact withDensity_mono (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (h x).1)
  · rw [← withDensity_const (ENNReal.ofReal M)]
    exact withDensity_mono (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (h x).2)

/-- Pointwise stationarity of the positive density gives stationarity of the
same measure under the original independent-innovation Gaussian update. -/
theorem advance_invariant_density {σ ρ : ℝ → ℝ} (hσ : Measurable σ)
    (hn : ∀ x, σ x ≠ 0) (hρ : Measurable ρ) (hp : ∀ x, 0 < ρ x)
    (hs : ∀ y, ρ y = ∫ x, ρ x * gaussianPDFReal x (variance (σ x)) y) :
    let η := (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (ρ x))
    advance σ η = η := by
  dsimp only
  rw [advance_withDensity hσ hn]
  congr 1
  funext y
  have hm : Measurable (fun x ↦ gaussianPDF x (variance (σ x)) y) :=
    measurable_uncurry_gaussianPDF.comp
      (measurable_id.prodMk ((measurable_variance.comp hσ).prodMk measurable_const))
  rw [lintegral_withDensity_eq_lintegral_mul volume hρ.ennreal_ofReal hm]
  have intg : Integrable (fun x ↦ ρ x * gaussianPDFReal x (variance (σ x)) y) := by
    by_contra hh
    exact (hp y).ne' ((hs y).trans (integral_undef hh))
  rw [hs y, ofReal_integral_eq_lintegral_ofReal intg
    (ae_of_all _ fun x ↦ mul_nonneg (hp x).le (gaussianPDFReal_nonneg ..))]
  exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (hp x).le).symm

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GaussianWalk.Smoothing

/-- Densities of reversed rows against Lebesgue measure. The invariant density
normalizes each row exactly where its stationary equation holds. -/
noncomputable def reverseRow (ρ : ℝ → ℝ) (a : ℝ → ℝ≥0) (x : ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y * gaussianPDFReal y (a y) x / ρ x))

theorem reverse_probability (ρ : ℝ → ℝ) (a : ℝ → ℝ≥0) (x : ℝ)
    (_hρ : ∀ y, 0 ≤ ρ y) (hx : 0 < ρ x)
    (hstat : (∫⁻ y, ENNReal.ofReal (ρ y * gaussianPDFReal y (a y) x)) = ENNReal.ofReal (ρ x)) :
    IsProbabilityMeasure (reverseRow ρ a x) := by
  constructor
  simp only [reverseRow, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [ENNReal.ofReal_div_of_pos hx, div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (by simpa using hx), hstat]
  exact ENNReal.mul_inv_cancel (by simp [hx]) ENNReal.ofReal_ne_top

/-- Fubini identifies the forward and reverse bilinear forms, on arbitrary
nonnegative measurable tests, with no integrability side conditions. -/
theorem gaussian_duality_nonneg (ρ : ℝ → ℝ) (hρ : Measurable ρ) (hpos : ∀ x, 0 < ρ x)
    (a : ℝ → ℝ≥0) (ha : Measurable a) (f g : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, ∫⁻ y, f x * g y * ENNReal.ofReal (ρ x) * gaussianPDF x (a x) y) =
      ∫⁻ y, ∫⁻ x, f x * g y * ENNReal.ofReal (ρ y) *
        ENNReal.ofReal (ρ x * gaussianPDFReal x (a x) y / ρ y) := by
  rw [lintegral_lintegral_swap (f := fun x y ↦ f x * g y * ENNReal.ofReal (ρ x) * gaussianPDF x (a x) y)
    (by
      unfold Function.uncurry gaussianPDF
      exact (((hf.comp measurable_fst).mul (hg.comp measurable_snd)).mul
        (hρ.comp measurable_fst).ennreal_ofReal).mul
        (measurable_uncurry_gaussianPDFReal.comp
          (measurable_fst.prodMk ((ha.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal
        |>.aemeasurable)]
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_div_of_pos (hpos y), ENNReal.ofReal_mul (hpos x).le, div_eq_mul_inv]
  rw [show f x * g y * ENNReal.ofReal (ρ y) *
        (ENNReal.ofReal (ρ x) * ENNReal.ofReal (gaussianPDFReal x (a x) y) * (ENNReal.ofReal (ρ y))⁻¹) =
      (f x * g y * ENNReal.ofReal (ρ x) * gaussianPDF x (a x) y) *
        (ENNReal.ofReal (ρ y) * (ENNReal.ofReal (ρ y))⁻¹) by unfold gaussianPDF; ac_rfl]
  simp [ENNReal.mul_inv_cancel (by simp [hpos y] : ENNReal.ofReal (ρ y) ≠ 0) ENNReal.ofReal_ne_top]

end GaussianWalk.Smoothing

end

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal

namespace GaussianWalk.Smoothing

/-- Uniform ellipticity minorizes each transition by half a unit Gaussian. -/
theorem forward_minorant (x y : ℝ) (v : ℝ≥0) (hv₁ : 1 ≤ (v : ℝ)) (hv₄ : (v : ℝ) ≤ 4) :
    gaussianPDFReal x 1 y / 2 ≤ gaussianPDFReal x v y := by
  have hv : 0 < (v : ℝ) := by linarith
  have hp : 0 < 2 * Real.pi := by positivity
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 hp
  have ht : 0 < Real.sqrt (2 * Real.pi * ↑v) := Real.sqrt_pos.2 (mul_pos hp hv)
  have hst : Real.sqrt (2 * Real.pi * ↑v) ≤ 2 * Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul hp.le]
    have : Real.sqrt (v : ℝ) ≤ 2 := by
      calc Real.sqrt (v : ℝ) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hv₄
           _ = 2 := by norm_num
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr this)]
  have hd : (Real.sqrt (2 * Real.pi))⁻¹ / 2 ≤ (Real.sqrt (2 * Real.pi * ↑v))⁻¹ := by
    rw [inv_eq_one_div, div_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le ht (by linarith)
  have he : Real.exp (-(y - x)^2 / 2) ≤ Real.exp (-(y-x)^2/(2 * ↑v)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
    linarith
  simpa [gaussianPDFReal, mul_div_right_comm] using
    mul_le_mul hd he (Real.exp_pos _).le (inv_pos.mpr ht).le

/-- The reverse row, computed relative to a bounded positive invariant density,
retains a fixed fraction of the same centered Gaussian. -/
theorem reverse_minorant (ρ : ℝ → ℝ) {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ x, m ≤ ρ x) (hhi : ∀ x, ρ x ≤ M)
    (x y : ℝ) (v : ℝ≥0) (hv₁ : 1 ≤ (v : ℝ)) (hv₄ : (v : ℝ) ≤ 4) :
    (m / (2 * M)) * gaussianPDFReal x 1 y ≤ ρ y * gaussianPDFReal y v x / ρ x := by
  have hx := lt_of_lt_of_le hm (hlo x)
  have hM := lt_of_lt_of_le hx (hhi x)
  have hsym : gaussianPDFReal x 1 y = gaussianPDFReal y 1 x := by
    simp only [gaussianPDFReal, sub_sq_comm y x]
  have hf := forward_minorant y x v hv₁ hv₄
  have hq := gaussianPDFReal_nonneg y 1 x
  rw [hsym, le_div_iff₀ hx]
  calc
    m / (2*M) * gaussianPDFReal y 1 x * ρ x
        ≤ m / (2*M) * gaussianPDFReal y 1 x * M :=
          mul_le_mul_of_nonneg_left (hhi x) (by positivity)
    _ = m * (gaussianPDFReal y 1 x / 2) := by field_simp
    _ ≤ ρ y * gaussianPDFReal y v x :=
      mul_le_mul (hlo y) hf (by positivity) (le_trans hm.le (hlo y))

/-- A pointwise density lower bound gives domination of Gaussian measures. -/
theorem measure_minorant (x : ℝ) (c : ℝ) (hc : 0 ≤ c) (g : ℝ → ℝ)
    (h : ∀ y, c * gaussianPDFReal x 1 y ≤ g y) :
    ENNReal.ofReal c • gaussianReal x 1 ≤
      volume.withDensity (fun y ↦ ENNReal.ofReal (g y)) := by
  rw [gaussianReal_of_var_ne_zero x one_ne_zero,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards with y
  simpa only [Pi.smul_apply, smul_eq_mul, gaussianPDF, ENNReal.ofReal_mul hc] using
    ENNReal.ofReal_le_ofReal (h y)

/-- Jensen's quadratic loss for a minorized row is bounded below by the variance
of the minorizing row. Both rows are probability measures. -/
theorem jensen_loss {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {c : ℝ} (hc : 0 ≤ c)
    (hdom : ENNReal.ofReal c • Q ≤ P) {f : Ω → ℝ}
    (hp : MemLp f 2 P) (hq : AEStronglyMeasurable f Q) :
    c * variance f Q ≤ (∫ y, f y ^ 2 ∂P) - (∫ y, f y ∂P)^2 := by
  let b := ∫ y, f y ∂P
  have hv : variance f Q ≤ ∫ y, (f y - b)^2 ∂Q := by
    rw [← variance_sub_const hq b]
    exact variance_le_expectation_sq (hq.sub aestronglyMeasurable_const)
  have hi : Integrable (fun y ↦ (f y - b)^2) P :=
    (hp.sub (memLp_const b)).integrable_sq
  have hmono := integral_mono_measure hdom (ae_of_all _ fun y ↦ sq_nonneg (f y - b)) hi
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul] at hmono
  calc c * variance f Q ≤ c * ∫ y, (f y - b)^2 ∂Q := mul_le_mul_of_nonneg_left hv hc
       _ ≤ ∫ y, (f y - b)^2 ∂P := hmono
       _ = variance f P := (variance_eq_integral hp.aemeasurable).symm
       _ = _ := variance_eq_sub hp

/-- Integrating the row inequality against a stationary measure produces the
loss of squared L² norm, for the forward operator or the reverse operator. -/
theorem integrated_jensen_loss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P Q : Ω → Measure Ω) [∀ x, IsProbabilityMeasure (P x)] [∀ x, IsProbabilityMeasure (Q x)]
    {c : ℝ} (hc : 0 ≤ c) (hdom : ∀ᵐ x ∂μ, ENNReal.ofReal c • Q x ≤ P x)
    (f : Ω → ℝ) (hp : ∀ᵐ x ∂μ, MemLp f 2 (P x))
    (hq : ∀ᵐ x ∂μ, AEStronglyMeasurable f (Q x))
    (hv : Integrable (fun x ↦ variance f (Q x)) μ)
    (h₂ : Integrable (fun x ↦ ∫ y, f y ^ 2 ∂P x) μ)
    (h₁ : Integrable (fun x ↦ (∫ y, f y ∂P x)^2) μ)
    (hstat : (∫ x, ∫ y, f y^2 ∂P x ∂μ) = ∫ y, f y^2 ∂μ) :
    c * (∫ x, variance f (Q x) ∂μ) ≤
      (∫ x, f x ^ 2 ∂μ) - ∫ x, (∫ y, f y ∂P x)^2 ∂μ := by
  rw [← integral_const_mul, ← hstat, ← integral_sub h₂ h₁]
  apply integral_mono_ae (hv.const_mul _) (h₂.sub h₁)
  filter_upwards [hdom, hp, hq] with x hd hp' hq'
  exact jensen_loss (P x) (Q x) hc hd hp' hq'

/-- A Gaussian row with arbitrary variance in [1,4] loses at least half of
the variance of the centered unit-variance transition. -/
theorem gaussian_row_loss (x : ℝ) (v : ℝ≥0) (hv₁ : 1 ≤ (v : ℝ)) (hv₄ : (v : ℝ) ≤ 4)
    (f : ℝ → ℝ) (hf : MemLp f 2 (gaussianReal x v)) (hf' : Measurable f) :
    (1/2 : ℝ) * variance f (gaussianReal x 1) ≤
      (∫ y, f y^2 ∂gaussianReal x v) - (∫ y, f y ∂gaussianReal x v)^2 := by
  apply jensen_loss _ _ (by norm_num) _ hf hf'.aestronglyMeasurable
  have hv : v ≠ 0 := by intro hv; norm_num [hv] at hv₁
  rw [gaussianReal_of_var_ne_zero x hv]
  apply measure_minorant x _ (by norm_num)
  intro y
  simpa only [one_div, inv_mul_eq_div] using forward_minorant x y v hv₁ hv₄

end GaussianWalk.Smoothing

end

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal

namespace GaussianWalk.Smoothing

noncomputable def average (P : Kernel ℝ ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, f y ∂P x

private theorem average_preserves {P : Kernel ℝ ℝ} [IsMarkovKernel P] {μ : Measure ℝ}
    (hstat : P ∘ₘ μ = μ) {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hr : ∀ x, f x ∈ Set.Icc 0 B) (hi : Integrable f μ) :
    Measurable (average P f) ∧ (∀ x, average P f x ∈ Set.Icc 0 B) ∧
    Integrable (average P f) μ ∧ (∫ x, average P f x ∂μ) = ∫ x, f x ∂μ := by
  have hi' : Integrable f (P ∘ₘ μ) := by rwa [hstat]
  have hrow (x : ℝ) : Integrable f (P x) :=
    (memLp_of_bounded (ae_of_all _ hr) hf.aestronglyMeasurable 1).integrable le_rfl
  refine ⟨hf.stronglyMeasurable.integral_kernel.measurable, fun x ↦ ⟨integral_nonneg fun y ↦
    (hr y).1, ?_⟩, ?_, ?_⟩
  · calc average P f x ≤ ∫ _ : ℝ, B ∂P x :=
           integral_mono (hrow x) (integrable_const B) fun y ↦ (hr y).2
         _ = B := by simp
  · have H := ((Measure.integrable_comp_iff hi'.aestronglyMeasurable).1 hi').2
    simp only [Real.norm_eq_abs, abs_of_nonneg (hr _).1] at H
    exact H
  · conv_rhs => rw [← hstat, Measure.comp_eq_comp_const_apply]
    rw [Measure.comp_eq_comp_const_apply] at hi'
    exact (ProbabilityTheory.Kernel.integral_comp hi').symm

/-- Every power of a stationary Markov operator preserves positivity, the
uniform bound and L¹ mass, and stays in L². -/
theorem average_orbit (P : Kernel ℝ ℝ) [IsMarkovKernel P] {μ : Measure ℝ}
    (hstat : P ∘ₘ μ = μ) {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hr : ∀ x, f x ∈ Set.Icc 0 B) (hi : Integrable f μ) (n : ℕ) :
    let g := (average P)^[n] f
    Measurable g ∧ (∀ x, g x ∈ Set.Icc 0 B) ∧ Integrable g μ ∧
      (∫ x, g x ∂μ) = (∫ x, f x ∂μ) ∧ MemLp g 2 μ := by
  have core (k : ℕ) :
      Measurable ((average P)^[k] f) ∧ (∀ x, (average P)^[k] f x ∈ Set.Icc 0 B) ∧
        Integrable ((average P)^[k] f) μ ∧ (∫ x, (average P)^[k] f x ∂μ) = ∫ x, f x ∂μ := by
    induction k with
    | zero => exact ⟨hf, hr, hi, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h₁,h₂,h₃,h₄⟩ := average_preserves hstat ih.1 ih.2.1 ih.2.2.1
      exact ⟨h₁,h₂,h₃,h₄.trans ih.2.2.2⟩
  obtain ⟨hm, hb, hi', he⟩ := core n
  refine ⟨hm, hb, hi', he, (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_⟩
  apply (hi'.const_mul B).mono' (hm.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hb x).2 (hb x).1

end GaussianWalk.Smoothing

end

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal NNReal

namespace GaussianWalk.Smoothing

noncomputable def forward (a : ℝ → ℝ≥0) (ha : Measurable a) : Kernel ℝ ℝ :=
  ⟨fun x ↦ gaussianReal x (a x), measurable_gaussianReal.comp (measurable_id.prodMk ha)⟩

instance (a : ℝ → ℝ≥0) (ha : Measurable a) : IsMarkovKernel (forward a ha) :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal x (a x)))⟩

private lemma reverse_meas (ρ : ℝ → ℝ) (hρ : Measurable ρ) (a : ℝ → ℝ≥0) (ha : Measurable a) :
    Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal
      (ρ z.2 * gaussianPDFReal z.2 (a z.2) z.1 / ρ z.1)) :=
  (((hρ.comp measurable_snd).mul (measurable_uncurry_gaussianPDFReal.comp
      (measurable_snd.prodMk ((ha.comp measurable_snd).prodMk measurable_fst)))).div
        (hρ.comp measurable_fst)).ennreal_ofReal

noncomputable def backward (ρ : ℝ → ℝ) (hρ : Measurable ρ) (a : ℝ → ℝ≥0)
    (ha : Measurable a) : Kernel ℝ ℝ :=
  ⟨reverseRow ρ a, by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [reverseRow, withDensity_apply _ hs]
    exact (reverse_meas ρ hρ a ha).lintegral_prod_right'⟩

theorem backward_markov (ρ : ℝ → ℝ) (hρ : Measurable ρ) (hp : ∀ x, 0 < ρ x)
    (a : ℝ → ℝ≥0) (ha : Measurable a)
    (hs : ∀ y, ρ y = ∫ x, ρ x * gaussianPDFReal x (a x) y) :
    IsMarkovKernel (backward ρ hρ a ha) := by
  constructor
  intro x
  apply reverse_probability ρ a x (fun y ↦ (hp y).le) (hp x)
  have hi : Integrable (fun y ↦ ρ y * gaussianPDFReal y (a y) x) := by
    by_contra h
    exact (hp x).ne' ((hs x).trans (integral_undef h))
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (fun y ↦ mul_nonneg (hp y).le (gaussianPDFReal_nonneg ..))), ← hs]

private theorem expand_pair (w : ℝ → ℝ≥0∞) (hw : Measurable w) (K : Kernel ℝ ℝ)
    (k : ℝ → ℝ → ℝ≥0∞) (hk : ∀ x, Measurable (k x))
    (hr : ∀ x, K x = volume.withDensity (k x)) (f g : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hg : Measurable g) :
    (∫⁻ x, f x * (∫⁻ y, g y ∂K x) ∂volume.withDensity w) =
      ∫⁻ x, ∫⁻ y, f x * g y * w x * k x y := by
  rw [lintegral_withDensity_eq_lintegral_mul (g := fun x ↦ f x * (∫⁻ y, g y ∂K x)) volume hw (hf.mul (hg.lintegral_kernel (κ := K)))]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply, hr x, lintegral_withDensity_eq_lintegral_mul volume (hk x) hg]
  rw [← mul_assoc, ← lintegral_const_mul (f := fun y ↦ k x y * g y) (μ := volume) (w x * f x) ((hk x).mul hg)]
  apply lintegral_congr
  intro y
  ac_rfl

theorem adjoint_pair (ρ : ℝ → ℝ) (hρ : Measurable ρ) (hp : ∀ x, 0 < ρ x)
    (a : ℝ → ℝ≥0) (ha : Measurable a) (hv : ∀ x, a x ≠ 0)
    (f g : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
    (∫⁻ x, f x * (∫⁻ y, g y ∂forward a ha x) ∂μ) =
      ∫⁻ y, g y * (∫⁻ x, f x ∂backward ρ hρ a ha y) ∂μ := by
  dsimp only
  rw [expand_pair _ hρ.ennreal_ofReal (forward a ha) (fun x ↦ gaussianPDF x (a x))
    (fun x ↦ measurable_gaussianPDF ..) (fun x ↦ gaussianReal_of_var_ne_zero x (hv x)) _ _ hf hg]
  rw [expand_pair _ hρ.ennreal_ofReal (backward ρ hρ a ha)
    (fun y x ↦ ENNReal.ofReal (ρ x * gaussianPDFReal x (a x) y / ρ y))
    (fun y ↦ (reverse_meas ρ hρ a ha).comp (measurable_const.prodMk measurable_id))
    (fun _ ↦ rfl) _ _ hg hf]
  simpa only [mul_comm (g _) (f _)] using gaussian_duality_nonneg ρ hρ hp a ha f g hf hg

/-- A Markov adjoint pair with an explicit bilinear identity preserves the
underlying measure in both directions. -/
theorem stationary_pair (μ : Measure ℝ) (P R : Kernel ℝ ℝ) [IsMarkovKernel P] [IsMarkovKernel R]
    (hpair : ∀ f g : ℝ → ℝ≥0∞, Measurable f → Measurable g →
      (∫⁻ x, f x * (∫⁻ y, g y ∂P x) ∂μ) = ∫⁻ y, g y * (∫⁻ x, f x ∂(R y)) ∂μ) :
    P ∘ₘ μ = μ ∧ R ∘ₘ μ = μ := by
  constructor
  · ext s hs
    have H := hpair 1 (s.indicator 1) measurable_one (measurable_one.indicator hs)
    simpa only [Pi.one_apply, lintegral_indicator_one hs, lintegral_const, measure_univ,
      mul_one, one_mul, Measure.bind_apply hs P.aemeasurable] using H
  · ext s hs
    have H := hpair (s.indicator 1) 1 (measurable_one.indicator hs) measurable_one
    simpa only [Pi.one_apply, lintegral_indicator_one hs, lintegral_const, measure_univ,
      mul_one, one_mul, Measure.bind_apply hs R.aemeasurable] using H.symm

/-- The real bilinear pairing needed when composing forward and backward
bounded nonnegative evolutions. The outer stationary measure may be infinite. -/
theorem real_adjoint_pair {μ : Measure ℝ} (P R : Kernel ℝ ℝ) [IsMarkovKernel P] [IsMarkovKernel R]
    (hpair : ∀ f g : ℝ → ℝ≥0∞, Measurable f → Measurable g →
      (∫⁻ x, f x * (∫⁻ y, g y ∂P x) ∂μ) = ∫⁻ y, g y * (∫⁻ x, f x ∂(R y)) ∂μ)
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) {A B : ℝ}
    (hfB : ∀ x, f x ∈ Set.Icc 0 A) (hgB : ∀ x, g x ∈ Set.Icc 0 B) :
    (∫ x, f x * average P g x ∂μ) = ∫ y, g y * average R f y ∂μ := by
  have bridge (K : Kernel ℝ ℝ) [IsMarkovKernel K] (u v : ℝ → ℝ)
      (hu : Measurable u) (hv : Measurable v) {M : ℝ} (hu₀ : ∀ x, 0 ≤ u x)
      (hvB : ∀ x, v x ∈ Set.Icc 0 M) :
      (∫ x, u x * average K v x ∂μ) =
        (∫⁻ x, ENNReal.ofReal (u x) * (∫⁻ y, ENNReal.ofReal (v y) ∂K x) ∂μ).toReal := by
    unfold average
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun x ↦ u x * ∫ y, v y ∂K x) (μ := μ)
      (ae_of_all _ fun x ↦ mul_nonneg (hu₀ x) (integral_nonneg fun y ↦ (hvB y).1))
      (hu.mul (hv.stronglyMeasurable.integral_kernel (κ := K)).measurable).aestronglyMeasurable]
    congr 1
    apply lintegral_congr
    intro x
    have hi : Integrable v (K x) := (memLp_of_bounded (ae_of_all _ hvB) hv.aestronglyMeasurable 1).integrable le_rfl
    rw [ENNReal.ofReal_mul (hu₀ x),
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y ↦ (hvB y).1)]
  rw [bridge P f g hf hg (fun x ↦ (hfB x).1) hgB,
    bridge R g f hg hf (fun x ↦ (hgB x).1) hfB, hpair _ _ hf.ennreal_ofReal hg.ennreal_ofReal]

end GaussianWalk.Smoothing

end

noncomputable section

open MeasureTheory ProbabilityTheory Set OMA.S_mo_476168
open scoped MeasureTheory ENNReal NNReal

namespace GaussianPass

/-- The update written using independent innovations agrees with application
of the state-dependent Markov transition kernel. -/
theorem advance_eq_forward {σ : ℝ → ℝ} (hσ : Measurable σ) (ν : Measure ℝ) :
    advance σ ν = GaussianWalk.Smoothing.forward (variance ∘ σ) (measurable_variance.comp hσ) ∘ₘ ν := by
  ext s hs
  rw [advance_apply hσ ν hs, Measure.bind_apply hs (Kernel.aemeasurable _)]
  rfl

/- The measurable innovation representation and independence argument below
are reused from shalunov's transition-law proof in PR #255135. -/
private theorem X_meas {Ω : Type} [MeasurableSpace Ω] (σ : ℝ → ℝ) (hσ : Measurable σ)
    (Y : ℕ → Ω → ℝ) (hY : ∀ j, Measurable (Y j)) (n : ℕ) : Measurable (X σ Y n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.add ((hσ.comp ih).mul (hY _))

theorem X_aemeas {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (σ : ℝ → ℝ) (hσ : Measurable σ)
    (Y : ℕ → Ω → ℝ) (hY : ∀ j, AEMeasurable (Y j) μ) (n : ℕ) : AEMeasurable (X σ Y n) μ := by
  induction n with
  | zero => exact aemeasurable_const
  | succ n ih => exact ih.add ((hσ.comp_aemeasurable ih).mul (hY _))

private theorem X_eval {A B : Type} (σ : ℝ → ℝ) (U : ℕ → A → ℝ) (V : ℕ → B → ℝ)
    (a : A) (b : B) (n : ℕ) (h : ∀ j ≤ n, U j a = V j b) : X σ U n a = X σ V n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [X, ih (fun j hj => h j (by omega)), h (n + 1) (by omega)]

theorem X_indep_next {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (σ : ℝ → ℝ)
    (hσ : Measurable σ) (Y : ℕ → Ω → ℝ) (hind : iIndepFun Y μ)
    (hY : ∀ j, AEMeasurable (Y j) μ) (n : ℕ) : IndepFun (X σ Y n) (Y (n+1)) μ := by
  let S := Finset.range (n+1)
  let T : Finset ℕ := {n+1}
  let U (j : ℕ) (y : S → ℝ) := if hj : j ∈ S then y ⟨j, hj⟩ else 0
  have hU (j : ℕ) : Measurable (U j) := by
    unfold U
    split <;> first | apply measurable_pi_apply | exact measurable_const
  have hdis : Disjoint S T := by simp [S,T]
  have hv := hind.indepFun_finset₀ S T hdis hY
  let k : T := ⟨n+1, by simp [T]⟩
  have hh := hv.comp (X_meas σ hσ U hU n) (measurable_pi_apply k)
  have hx : (fun ω : Ω => X σ U n (fun i : S => Y i ω)) = X σ Y n := by
    funext ω
    apply X_eval
    intro i hi
    have hi' : i ∈ S := Finset.mem_range.mpr (by omega)
    simp [U,hi']
  change IndepFun (fun ω : Ω => X σ U n (fun i : S => Y i ω)) (Y (n+1)) μ at hh
  simpa only [hx] using hh

private theorem law_iterate {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (σ : ℝ → ℝ) (hσ : Measurable σ)
    (Y : ℕ → Ω → ℝ) (hind : iIndepFun Y μ) (hlaw : ∀ j, μ.map (Y j) = gaussianReal 0 1)
    (n : ℕ) : μ.map (X σ Y n) =
      (fun ν : Measure ℝ => (ν.prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ => p.1 + σ p.1 * p.2))^[n] (Measure.dirac 0) := by
  have hY (j : ℕ) : AEMeasurable (Y j) μ := by
    apply AEMeasurable.of_map_ne_zero
    rw [hlaw]
    exact NeZero.ne _
  induction n with
  | zero => simp [X, Measure.map_const]
  | succ n ih =>
    have hpair := (X_indep_next σ hσ Y hind hY n).map_prod_eq_prod_map_map
      (X_aemeas σ hσ Y hY n) (hY _)
    rw [Function.iterate_succ_apply', ← ih, ← hlaw (n+1), ← hpair]
    let step (p : ℝ × ℝ) := p.1 + σ p.1 * p.2
    have hstep : Measurable step := measurable_fst.add ((hσ.comp measurable_fst).mul measurable_snd)
    exact (AEMeasurable.map_map_of_aemeasurable hstep.aemeasurable
      ((X_aemeas σ hσ Y hY n).prodMk (hY _))).symm

/-- An N-step interval estimate for the seeded Gaussian kernel gives exactly the
merged statement, with the same universal constant for every probability space. -/
theorem target_of_seeded_bound
    (hbound : ∃ C : ℝ, ∀ (σ : ℝ → ℝ) (hσ : Measurable σ),
      (∀ x, σ x ∈ Icc (1:ℝ) 2) → ∀ n : ℕ, 1 ≤ n →
        ((fun ν : Measure ℝ ↦ GaussianWalk.Smoothing.forward (variance ∘ σ)
          (measurable_variance.comp hσ) ∘ₘ ν)^[n-1] (gaussianReal 0 (variance (σ 0))))
          (Icc (-1:ℝ) 1) ≤ ENNReal.ofReal (C / Real.sqrt n)) :
    type_of% @OMA.S_mo_476168.main := by
  obtain ⟨C, hC⟩ := hbound
  refine ⟨C, ?_⟩
  intro Ω _ _ Y hind hY σ hσ hr n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have H := hC σ hσ hr (k+1) (by omega)
  rw [Nat.add_sub_cancel] at H
  have step : advance σ = fun ν : Measure ℝ ↦ GaussianWalk.Smoothing.forward (variance ∘ σ)
      (measurable_variance.comp hσ) ∘ₘ ν := funext (advance_eq_forward hσ)
  have law := law_iterate volume σ hσ Y hind hY (k+1)
  change volume.map (X σ Y (k+1)) = (advance σ)^[k+1] (Measure.dirac 0) at law
  rw [Function.iterate_succ_apply, advance_dirac hσ 0, step] at law
  rw [← law] at H
  have hAe (j : ℕ) : AEMeasurable (Y j) volume := by
    apply AEMeasurable.of_map_ne_zero
    rw [hY]
    exact NeZero.ne _
  rw [Measure.map_apply_of_aemeasurable (X_aemeas σ hσ Y hAe (k+1)) measurableSet_Icc] at H
  exact H

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GaussianPass

/-- A nonzero common minorant of a Markov kernel produces a stationary probability.
The proof sums the excursions between regenerations, and works on an arbitrary measurable
space without topological regularity of the kernel. -/
theorem stationary_of_minorant {α : Type*} [MeasurableSpace α]
    (P : Kernel α α) [IsMarkovKernel P] (ν : Measure α) [IsFiniteMeasure ν]
    (ha : ν univ ≠ 0) (hminor : ∀ x, ν ≤ P x) :
    ∃ μ : Measure α, IsProbabilityMeasure μ ∧ P ∘ₘ μ = μ := by
  have : Nonempty α := by
    classical
    by_contra hempty
    let : IsEmpty α := not_nonempty_iff.mp hempty
    exact ha (Measure.apply_eq_zero_of_isEmpty ν _)
  have hmass : ν univ ≤ 1 := (hminor (Classical.arbitrary α) univ).trans_eq (measure_univ)
  let R : Kernel α α := ⟨fun x ↦ P x - ν, by
    refine Measure.measurable_measure.mpr fun s hs ↦ ?_
    simp only [Measure.sub_apply hs (hminor _)]
    exact (P.measurable_coe hs).sub measurable_const⟩
  let u : ℕ → Measure α := fun n ↦ (fun m : Measure α ↦ R ∘ₘ m)^[n] ν
  have hzero : u 0 = ν := rfl
  have hsucc (n : ℕ) : u (n+1) = R ∘ₘ u n := Function.iterate_succ_apply' _ _ _
  have hr (x) : R x univ = 1 - ν univ := by
    change (P x - ν) univ = _
    rw [Measure.sub_apply MeasurableSet.univ (hminor x), measure_univ]
  have htotal (n : ℕ) : u n univ = (1 - ν univ)^n * ν univ := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      rw [hsucc, Measure.bind_apply MeasurableSet.univ R.aemeasurable]
      simp_rw [hr]
      rw [lintegral_const, ih, pow_succ']
      ac_rfl
  let μ := Measure.sum u
  have hp : IsProbabilityMeasure μ := by
    constructor
    rw [show μ = Measure.sum u from rfl, Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [htotal]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top hmass,
      ENNReal.inv_mul_cancel ha (measure_ne_top _ _)]
  refine ⟨μ, hp, ?_⟩
  have hP : P = Kernel.const α ν + R := by
    apply DFunLike.ext
    intro x
    change P x = ν + (P x - ν)
    rw [add_comm, Measure.sub_add_cancel_of_le (hminor x)]
  have hconst : Kernel.const α ν ∘ₘ μ = ν := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.const α ν).aemeasurable]
    simp [Kernel.const_apply, hp.measure_univ]
  rw [hP, Measure.add_comp, hconst]
  have hbind : R ∘ₘ μ = Measure.sum (fun n ↦ u (n+1)) := by
    simp_rw [hsucc]
    exact Measure.bind_sum u R R.aemeasurable
  rw [hbind]
  ext s hs
  simp only [Measure.add_apply, Measure.sum_apply _ hs, μ]
  exact (tsum_eq_zero_add' (f := fun n ↦ u n s) ENNReal.summable).symm

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

namespace GaussianPass

def circleRep (L : ℝ) [Fact (0 < L)] (x : AddCircle L) : ℝ :=
  (AddCircle.measurableEquivIoc L 0 x).val

theorem measurable_circleRep (L : ℝ) [Fact (0 < L)] : Measurable (circleRep L) :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc L 0).measurable

def wrappedTransition (L : ℝ) [Fact (0 < L)]
    (a : AddCircle L → ℝ≥0) (ha : Measurable a) : Kernel (AddCircle L) (AddCircle L) :=
  ⟨fun x ↦ (gaussianReal (circleRep L x) (a x)).map ((↑) : ℝ → AddCircle L),
    (Measure.measurable_map _ AddCircle.measurable_mk').comp
      (measurable_gaussianReal.comp ((measurable_circleRep L).prodMk ha))⟩

instance (L : ℝ) [Fact (0 < L)] (a : AddCircle L → ℝ≥0) (ha : Measurable a) :
    IsMarkovKernel (wrappedTransition L a ha) where
  isProbabilityMeasure _x := Measure.isProbabilityMeasure_map AddCircle.measurable_mk'.aemeasurable

def minorizingConstant (L : ℝ) : ℝ := (Real.sqrt (8 * Real.pi))⁻¹ * Real.exp (-L^2)

theorem minorizingConstant_pos (L : ℝ) : 0 < minorizingConstant L := by
  unfold minorizingConstant
  positivity

theorem gaussian_lower_on_period {L m y : ℝ} {a : ℝ≥0}
    (hm : m ∈ Ioc 0 L) (hy : y ∈ Ioc 0 L) (ha : 1 ≤ a) (ha' : a ≤ 4) :
    minorizingConstant L ≤ gaussianPDFReal m a y := by
  obtain ⟨hm0,hmL⟩ := hm
  obtain ⟨hy0,hyL⟩ := hy
  have ha₁ : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have ha₄ : (a:ℝ) ≤ 4 := by exact_mod_cast ha'
  have hsq : (y-m)^2 ≤ L^2 := by
    nlinarith [mul_nonneg (show 0 ≤ L-(y-m) by linarith) (show 0 ≤ L+(y-m) by linarith)]
  unfold minorizingConstant gaussianPDFReal
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · apply (inv_le_inv₀ (by positivity) (by positivity)).2
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, mul_nonneg (by linarith : 0 ≤ 4-(a:ℝ)) Real.pi_pos.le])
  · apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity : 0 < 2 * (a:ℝ))).2
    nlinarith [mul_nonneg (sq_nonneg L) (show 0 ≤ 2*(a:ℝ)-1 by linarith)]

theorem restricted_volume_minorant {L m : ℝ} {a : ℝ≥0}
    (hm : m ∈ Ioc 0 L) (ha : 1 ≤ a) (ha' : a ≤ 4) :
    ENNReal.ofReal (minorizingConstant L) • volume.restrict (Ioc 0 L) ≤ gaussianReal m a := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  have ha0 : a ≠ 0 := by positivity
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    gaussianReal_apply _ ha0]
  calc
    _ = ∫⁻ y in s ∩ Ioc 0 L, ENNReal.ofReal (minorizingConstant L) := by simp
    _ ≤ ∫⁻ y in s ∩ Ioc 0 L, gaussianPDF m a y := by
      apply setLIntegral_mono' (hs.inter measurableSet_Ioc)
      exact fun y hy ↦ ENNReal.ofReal_le_ofReal (gaussian_lower_on_period hm hy.2 ha ha')
    _ ≤ _ := lintegral_mono_set inter_subset_left

/-- A stationary probability for the actual wrapped Gaussian walk with arbitrary measurable
variance profile in [1,4]. Haar measure on this circle has total mass L. -/
theorem wrapped_stationary (L : ℝ) [hL : Fact (0 < L)]
    (a : AddCircle L → ℝ≥0) (ha : Measurable a) (hav : ∀ x, a x ∈ Icc 1 4) :
    ∃ μ : Measure (AddCircle L), IsProbabilityMeasure μ ∧ wrappedTransition L a ha ∘ₘ μ = μ := by
  let c := ENNReal.ofReal (minorizingConstant L)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (minorizingConstant_pos L)).ne'
  let : IsFiniteMeasure (c • (volume : Measure (AddCircle L))) :=
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  apply stationary_of_minorant (wrappedTransition L a ha) (c • volume)
  · simp [Measure.smul_apply, smul_eq_mul, hc, hL.out, AddCircle.measure_univ]
  · intro x
    have hm : circleRep L x ∈ Ioc 0 L := by
      simpa [circleRep] using (AddCircle.measurableEquivIoc L 0 x).2
    have h := Measure.map_mono (restricted_volume_minorant hm (hav x).1 (hav x).2)
      (AddCircle.measurable_mk' (a := L))
    have hp := (AddCircle.measurePreserving_mk L 0).map_eq
    simp only [zero_add] at hp
    rw [Measure.map_smul, hp] at h
    exact h

end GaussianPass

end

noncomputable section

open ProbabilityTheory MeasureTheory Set
open scoped Interval
open scoped NNReal

namespace GaussianPass

/-- Removing the variance-dependent normalizing constant leaves a density
which increases pointwise with the positive variance. -/
theorem scaled_gaussian_mono (m x : ℝ) {v w : ℝ≥0} (hv : 0 < v) (hvw : v ≤ w) :
    Real.sqrt (v : ℝ) * gaussianPDFReal m v x ≤
      Real.sqrt (w : ℝ) * gaussianPDFReal m w x := by
  have normForm (t : ℝ≥0) (ht : 0 < t) :
      Real.sqrt (t : ℝ) * gaussianPDFReal m t x =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x-m)^2 / (2*(t:ℝ))) := by
    have htr : 0 < (t : ℝ) := ht
    have hrt : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.2 htr).ne'
    rw [gaussianPDFReal, Real.sqrt_mul' _ t.coe_nonneg]
    simp [mul_inv_rev, ← mul_assoc, hrt]
  have hvr : 0 < (v:ℝ) := hv
  have hwr : 0 < (w:ℝ) := lt_of_lt_of_le hv hvw
  have hvwr : (v:ℝ) ≤ (w:ℝ) := hvw
  rw [normForm v hv, normForm w (lt_of_lt_of_le hv hvw)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff₀ (by positivity : 0 < 2*(v:ℝ)) (by positivity : 0 < 2*(w:ℝ))).mpr
  exact mul_le_mul_of_nonpos_left (by linarith : 2*(v:ℝ) ≤ 2*(w:ℝ)) (neg_nonpos.mpr (sq_nonneg _))

/-- A common comparison constant for all the variances used by the
smoothed occupation kernel. -/
theorem density_le_three {v w : ℝ≥0} (m x : ℝ)
    (hv : 1 ≤ v) (hvw : v ≤ w) (hw : w ≤ 5) :
    gaussianPDFReal m v x ≤ 3 * gaussianPDFReal m w x := by
  have h₁ : 1 ≤ Real.sqrt (v : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ v from hv)
  have h₂ : Real.sqrt (w : ℝ) ≤ 3 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, by nlinarith [show (w : ℝ) ≤ 5 from hw]⟩
  calc
    gaussianPDFReal m v x ≤ Real.sqrt (v : ℝ) * gaussianPDFReal m v x :=
      le_mul_of_one_le_left (gaussianPDFReal_nonneg ..) h₁
    _ ≤ Real.sqrt (w : ℝ) * gaussianPDFReal m w x :=
      scaled_gaussian_mono m x (zero_lt_one.trans_le hv) hvw
    _ ≤ 3 * gaussianPDFReal m w x :=
      mul_le_mul_of_nonneg_right h₂ (gaussianPDFReal_nonneg ..)

/-- The variance-regularized Gaussian occupation kernel, on the line.
The harmless use of the positive part extends the time integrand to
all real times, without changing it on the interval of integration. -/
noncomputable def occupation (m : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ t in 0..(v : ℝ), gaussianPDFReal m (1 + t.toNNReal) x

private theorem continuous_timeDensity (m x : ℝ) :
    Continuous (fun t : ℝ ↦ gaussianPDFReal m (1 + t.toNNReal) x) := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_add, NNReal.coe_one]
  fun_prop (disch := intros; positivity)

/-- The occupation kernel controls one step from below and is
controlled by the five-step constant-variance Gaussian from above. -/
theorem occupation_bounds (m x : ℝ) (v : ℝ≥0) (hv : 1 ≤ v) (hv' : v ≤ 4) :
    gaussianPDFReal m v x / 3 ≤ occupation m v x ∧
      occupation m v x ≤ 12 * gaussianPDFReal m 5 x := by
  let f (t : ℝ) := gaussianPDFReal m (1 + t.toNNReal) x
  have hcont : Continuous f := continuous_timeDensity m x
  have hv₁ : 1 ≤ (v : ℝ) := hv
  have hv₄ : (v : ℝ) ≤ 4 := hv'
  have hv₀ : 0 ≤ (v : ℝ) := v.coe_nonneg
  constructor
  · have hsmall := intervalIntegral.integral_mono_on (μ := volume)
        (show (v : ℝ) - 1 ≤ v by linarith)
        (intervalIntegrable_const (c := gaussianPDFReal m v x / 3))
        (hcont.intervalIntegrable _ _) (fun t (ht : t ∈ Icc ((v : ℝ)-1) v) ↦ by
          have ht₀ : 0 ≤ t := by linarith [ht.1]
          have hlow : v ≤ 1 + t.toNNReal := by
            change (v : ℝ) ≤ ((1 + t.toNNReal : ℝ≥0) : ℝ)
            simpa [Real.coe_toNNReal _ ht₀] using (show (v : ℝ) ≤ 1+t by linarith [ht.1])
          have hhigh : 1 + t.toNNReal ≤ 5 := by
            change ((1 + t.toNNReal : ℝ≥0) : ℝ) ≤ 5
            simpa [Real.coe_toNNReal _ ht₀] using (show 1+t ≤ 5 by linarith [ht.2])
          exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).2
            (by simpa [f, mul_comm] using density_le_three m x hv hlow hhigh))
    have hsub := intervalIntegral.integral_mono_interval (μ := volume)
       (show 0 ≤ (v : ℝ)-1 by linarith) (show (v : ℝ)-1 ≤ v by linarith)
       (le_refl (v : ℝ)) (ae_of_all _ (fun t ↦ gaussianPDFReal_nonneg m (1+t.toNNReal) x))
       (hcont.intervalIntegrable 0 v)
    rw [intervalIntegral.integral_const] at hsmall
    simp only [smul_eq_mul] at hsmall
    change _ ≤ ∫ t in 0..(v : ℝ), f t
    rw [show (v : ℝ) - ((v : ℝ) - 1) = 1 by ring, one_mul] at hsmall
    exact hsmall.trans hsub
  · have hupper := intervalIntegral.integral_mono_on (μ := volume) hv₀
        (hcont.intervalIntegrable 0 v) (intervalIntegrable_const (c := 3 * gaussianPDFReal m 5 x))
        (fun t (ht : t ∈ Icc 0 (v : ℝ)) ↦ by
          have hlow : (1 : ℝ≥0) ≤ 1+t.toNNReal := by simp
          have hhigh : 1 + t.toNNReal ≤ 5 := by
            change ((1 + t.toNNReal : ℝ≥0) : ℝ) ≤ 5
            simpa [Real.coe_toNNReal _ ht.1] using (show 1+t ≤ 5 by linarith [ht.2])
          exact density_le_three m x hlow hhigh (le_refl 5))
    rw [intervalIntegral.integral_const] at hupper
    simp only [sub_zero, smul_eq_mul] at hupper
    exact hupper.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hv₄) (gaussianPDFReal_nonneg m 5 x)])

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory

namespace GaussianPass

/-- Propagate a stationary one-step minorization through a convolution
semigroup. This also applies to the wrapped Gaussians on an additive circle. -/
theorem convolution_minorization_iterate {G : Type*} [AddMonoid G]
    [MeasurableSpace G] [MeasurableAdd₂ G] (g : ℕ → Measure G)
    [∀ n, SFinite (g n)] (hg₀ : g 0 = Measure.dirac 0)
    (hg : ∀ n, g n ∗ g 1 = g (n+1)) (μ : Measure G) [SFinite μ]
    (b : ℝ≥0∞) (h₁ : μ ∗ g 1 ≤ b • μ) (n : ℕ) :
    μ ∗ g n ≤ b^n • μ := by
  induction n with
  | zero => simp [hg₀]
  | succ n ih =>
    calc
      μ ∗ g (n+1) = (μ ∗ g n) ∗ g 1 := by rw [← hg n, Measure.conv_assoc]
      _ ≤ (b^n • μ) ∗ g 1 :=
        Measure.map_mono (Measure.prod_mono ih le_rfl) measurable_add
      _ = b^n • (μ ∗ g 1) := Measure.conv_smul_left ..
      _ ≤ b^n • (b • μ) := by gcongr
      _ = b^(n+1) • μ := by rw [smul_smul, pow_succ]

theorem gaussian_five_step_domination (μ : Measure ℝ) [SFinite μ]
    (h : μ ∗ gaussianReal 0 1 ≤ (2 : ℝ≥0∞) • μ) :
    μ ∗ gaussianReal 0 5 ≤ (32 : ℝ≥0∞) • μ := by
  let g (n : ℕ) := gaussianReal 0 (n : ℝ≥0)
  have hg₀ : g 0 = Measure.dirac 0 := by simp [g]
  have hg (n : ℕ) : g n ∗ g 1 = g (n+1) := by
    simp [g, gaussianReal_conv_gaussianReal]
  have hcoef : (2 : ℝ≥0∞)^5 = 32 := by norm_num
  simpa [g, hcoef] using convolution_minorization_iterate g hg₀ hg μ 2 (by simpa [g] using h) 5

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal NNReal

namespace GaussianPass

/-- Mix a family of real densities with a measure of starting points. -/
noncomputable def mixDensity (μ : Measure ℝ) (f : ℝ → ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ∫⁻ x, ENNReal.ofReal (f x y) ∂μ)

theorem mixDensity_le (μ : Measure ℝ) (f g : ℝ → ℝ → ℝ)
    (c : ℝ≥0) (h : ∀ x y, f x y ≤ c * g x y) :
    mixDensity μ f ≤ (c : ℝ≥0∞) • mixDensity μ g := by
  unfold mixDensity
  rw [← withDensity_smul' _ _ ENNReal.coe_ne_top]
  refine withDensity_mono (ae_of_all _ (fun y ↦ ?_))
  change (∫⁻ x, ENNReal.ofReal (f x y) ∂μ) ≤ c * ∫⁻ x, ENNReal.ofReal (g x y) ∂μ
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (h x y)).trans_eq ?_
  rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- A constant-variance mixture is a convolution. -/
theorem mixDensity_gaussian (μ : Measure ℝ) [SFinite μ] (v : ℝ≥0) (hv : v ≠ 0) :
    mixDensity μ (fun x y ↦ gaussianPDFReal x v y) = μ ∗ gaussianReal 0 v := by
  ext s hs
  rw [mixDensity, withDensity_apply _ hs, Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply (measurable_add hs)]
  change (∫⁻ y in s, ∫⁻ x, gaussianPDF x v y ∂μ) =
    ∫⁻ x, gaussianReal 0 v ((x+·) ⁻¹' s) ∂μ
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x ↦ ?_
    rw [← gaussianReal_apply x hv s, ← Measure.map_apply (measurable_const_add x) hs,
      gaussianReal_map_const_add, zero_add]
  · exact (measurable_uncurry_gaussianPDF.comp
       (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).aemeasurable

theorem variance_one_dominated (m x : ℝ) (v : ℝ≥0) (hv : 1 ≤ v) (hv' : v ≤ 4) :
    gaussianPDFReal m 1 x ≤ 2 * gaussianPDFReal m v x := by
  have h := scaled_gaussian_mono m x (v := 1) zero_lt_one hv
  simp only [NNReal.coe_one, Real.sqrt_one, one_mul] at h
  have hsqrt : Real.sqrt (v : ℝ) ≤ 2 := (Real.sqrt_le_iff).2
    ⟨by norm_num, by nlinarith [show (v : ℝ) ≤ 4 from hv']⟩
  exact h.trans (mul_le_mul_of_nonneg_right hsqrt (gaussianPDFReal_nonneg ..))

/-- Given stationarity and constant occupation, the stationary measure is
uniformly comparable to Lebesgue measure, independently of the period.
The formula is on the line, so it also applies to a periodically lifted
stationary measure. -/
theorem invariant_bounds_of_occupation (μ : Measure ℝ) [SFinite μ]
    (v : ℝ → ℝ≥0) (h₁ : ∀ x, 1 ≤ v x) (h₄ : ∀ x, v x ≤ 4)
    (hstationary : mixDensity μ (fun x y ↦ gaussianPDFReal x (v x) y) = μ)
    (A : ℝ≥0∞)
    (hoccupation : mixDensity μ (fun x y ↦ occupation x (v x) y) = A • volume) :
    μ ≤ (3 * A) • volume ∧ A • volume ≤ (384 : ℝ≥0∞) • μ := by
  have hone := mixDensity_le μ _ _ 2 (fun x y ↦ variance_one_dominated x y (v x) (h₁ x) (h₄ x))
  rw [mixDensity_gaussian μ 1 one_ne_zero, hstationary] at hone
  have hfive := gaussian_five_step_domination μ (by simpa using hone)
  have hlow := mixDensity_le μ _ _ 3 (fun x y ↦
      show gaussianPDFReal x (v x) y ≤ (3 : ℝ≥0) * occupation x (v x) y by
        have h := (occupation_bounds x y (v x) (h₁ x) (h₄ x)).1
        norm_num
        linarith)
  rw [hstationary, hoccupation, smul_smul] at hlow
  have hupp := mixDensity_le μ _ _ 12 (fun x y ↦
       (occupation_bounds x y (v x) (h₁ x) (h₄ x)).2)
  rw [hoccupation, mixDensity_gaussian μ 5 (by norm_num)] at hupp
  constructor
  · simpa using hlow
  · calc
      A • volume ≤ (12 : ℝ≥0∞) • (μ ∗ gaussianReal 0 5) := by simpa using hupp
      _ ≤ (12 : ℝ≥0∞) • ((32 : ℝ≥0∞) • μ) := by gcongr
      _ = (384 : ℝ≥0∞) • μ := by rw [smul_smul]; norm_num
end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal NNReal

namespace GaussianPass

theorem wrappedTransition_apply (L : ℝ) [Fact (0 < L)]
    (a : AddCircle L → ℝ≥0) (ha : Measurable a) (x : AddCircle L) :
    wrappedTransition L a ha x = (gaussianReal (circleRep L x) (a x)).map ((↑):ℝ → AddCircle L) := rfl

@[simp] theorem wrap_circleRep (L : ℝ) [Fact (0 < L)] (x : AddCircle L) :
    ((circleRep L x : ℝ) : AddCircle L) = x :=
  AddCircle.coe_equivIoc (p := L) (a := 0)

theorem map_wrap_rep {L : ℝ} [Fact (0 < L)] (μ : Measure (AddCircle L)) :
    (μ.map (circleRep L)).map ((↑) : ℝ → AddCircle L) = μ := by
  rw [Measure.map_map AddCircle.measurable_mk' (measurable_circleRep L)]
  simpa only [Function.comp_def, wrap_circleRep] using (Measure.map_id' (μ := μ))

/-- A Gaussian mixture on any fundamental domain, pushed down to the circle,
is exactly one step of the wrapped walk. -/
theorem wrap_mixDensity_step (L : ℝ) [Fact (0 < L)] (μ : Measure (AddCircle L)) [IsFiniteMeasure μ]
    (a : AddCircle L → ℝ≥0) (ha : Measurable a) (hv : ∀ x, a x ≠ 0) :
    (mixDensity (μ.map (circleRep L)) (fun x y ↦ gaussianPDFReal x (a (x : AddCircle L)) y)).map
      ((↑) : ℝ → AddCircle L) = wrappedTransition L a ha ∘ₘ μ := by
  let q : ℝ → AddCircle L := ((↑) : ℝ → AddCircle L)
  have hq : Measurable q := AddCircle.measurable_mk'
  let v := a ∘ q
  have ha' : Measurable v := ha.comp hq
  ext s hs
  change (mixDensity (μ.map (circleRep L)) (fun x y ↦ gaussianPDFReal x (v x) y)).map q s = _
  rw [Measure.map_apply hq hs, mixDensity, withDensity_apply _ (hq hs),
    Measure.bind_apply hs (wrappedTransition L a ha).aemeasurable]
  change (∫⁻ y in q ⁻¹' s, ∫⁻ x, gaussianPDF x (v x) y ∂(μ.map (circleRep L))) =
    ∫⁻ x, ((gaussianReal (circleRep L x) (a x)).map q) s ∂μ
  rw [lintegral_lintegral_swap]
  · have hInner (m : ℝ) : (∫⁻ y in q ⁻¹' s, gaussianPDF m (v m) y) =
        gaussianReal m (v m) (q ⁻¹' s) := (gaussianReal_apply _ (hv _) _).symm
    simp_rw [hInner]
    have hI : Measurable (fun m : ℝ ↦ gaussianReal m (v m) (q ⁻¹' s)) :=
      (Measure.measurable_coe (hq hs)).comp
        (measurable_gaussianReal.comp (measurable_id.prodMk ha'))
    rw [lintegral_map hI (measurable_circleRep L)]
    apply lintegral_congr
    intro x
    rw [Measure.map_apply hq hs]
    simp only [v, q, Function.comp_apply, wrap_circleRep]
  · exact (measurable_uncurry_gaussianPDF.comp
      (measurable_snd.prodMk ((ha'.comp measurable_snd).prodMk measurable_fst))).aemeasurable

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory NNReal ENNReal

namespace GaussianPass

/-- Gaussian convolution powers and their minorization descend through every
measurable additive quotient, including the canonical map to a circle. -/
theorem wrapped_gaussian_five_step {G : Type*} [AddMonoid G]
    [MeasurableSpace G] [MeasurableAdd₂ G] (q : ℝ →+ G) (hq : Measurable q)
    (π : Measure G) [SFinite π] (h : π ∗ (gaussianReal 0 1).map q ≤ (2 : ℝ≥0∞) • π) :
    π ∗ (gaussianReal 0 5).map q ≤ (32 : ℝ≥0∞) • π := by
  let g (n : ℕ) := (gaussianReal 0 (n : ℝ≥0)).map q
  have hg₀ : g 0 = Measure.dirac 0 := by simp [g, Measure.map_dirac' hq]
  have hg (n : ℕ) : g n ∗ g 1 = g (n+1) := by
    simp [g, ← Measure.map_conv_addMonoidHom q hq, gaussianReal_conv_gaussianReal]
  have hcoef : (2 : ℝ≥0∞)^5 = 32 := by norm_num
  simpa [g, hcoef] using convolution_minorization_iterate g hg₀ hg π 2 (by simpa [g] using h) 5

/-- Uniform equivalence between a finite stationary law on a quotient circle and
the reference measure with constant occupation. The measure ν may be supported
on any choice of real representatives of the circle; π is its pushforward.
The factors 12 and 384 are independent of the period. -/
theorem wrapped_invariant_bounds {G : Type*} [AddMonoid G]
    [MeasurableSpace G] [MeasurableAdd₂ G] (q : ℝ →+ G) (hq : Measurable q)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (refVol : Measure G)
    (v : ℝ → ℝ≥0) (h₁ : ∀ x, 1 ≤ v x) (h₄ : ∀ x, v x ≤ 4)
    (hstat : (mixDensity ν (fun x y ↦ gaussianPDFReal x (v x) y)).map q = ν.map q)
    (A : ℝ≥0∞) (ha : 1 ≤ A) (hA : A ≤ 4)
    (hocc : (mixDensity ν (fun x y ↦ occupation x (v x) y)).map q = A • refVol) :
    ν.map q ≤ (12 : ℝ≥0∞) • refVol ∧ refVol ≤ (384 : ℝ≥0∞) • ν.map q := by
  have hone := Measure.map_mono (mixDensity_le ν _ _ 2
    (fun x y ↦ variance_one_dominated x y (v x) (h₁ x) (h₄ x))) hq
  rw [mixDensity_gaussian ν 1 one_ne_zero, Measure.map_conv_addMonoidHom q hq,
    Measure.map_smul, hstat] at hone
  have hfive := wrapped_gaussian_five_step q hq (ν.map q) (by simpa using hone)
  have hlow := Measure.map_mono (mixDensity_le ν _ _ 3 (fun x y ↦
      show gaussianPDFReal x (v x) y ≤ (3 : ℝ≥0) * occupation x (v x) y by
        have h := (occupation_bounds x y (v x) (h₁ x) (h₄ x)).1
        norm_num
        linarith)) hq
  rw [hstat, Measure.map_smul, hocc, smul_smul] at hlow
  have hupp := Measure.map_mono (mixDensity_le ν _ _ 12 (fun x y ↦
       (occupation_bounds x y (v x) (h₁ x) (h₄ x)).2)) hq
  rw [hocc, Measure.map_smul, mixDensity_gaussian ν 5 (by norm_num),
    Measure.map_conv_addMonoidHom q hq] at hupp
  constructor
  · calc
      ν.map q ≤ (3 * A) • refVol := by simpa using hlow
      _ ≤ (3 * 4 : ℝ≥0∞) • refVol := by gcongr
      _ = (12 : ℝ≥0∞) • refVol := by norm_num
  · calc
      refVol = (1 : ℝ≥0∞) • refVol := (one_smul _ _).symm
      _ ≤ A • refVol := by gcongr
      _ ≤ (12 : ℝ≥0∞) • (ν.map q ∗ (gaussianReal 0 5).map q) := by simpa using hupp
      _ ≤ (12 : ℝ≥0∞) • ((32 : ℝ≥0∞) • ν.map q) := by gcongr
      _ = (384 : ℝ≥0∞) • ν.map q := by rw [smul_smul]; norm_num

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory

namespace GaussianPass

/-- Every wrapped walk has a stationary measure of mass L with ellipticity
constants independent of L and independent of its measurable variance profile. -/
theorem bounded_wrapped_stationary_of_occupation (L : ℝ) [hL : Fact (0 < L)]
    (a : AddCircle L → ℝ≥0) (ha : Measurable a) (hav : ∀ x, a x ∈ Icc 1 4)
    (hOccupation : ∀ (μ : Measure (AddCircle L)), IsProbabilityMeasure μ →
      wrappedTransition L a ha ∘ₘ μ = μ →
      (mixDensity (μ.map (circleRep L)) (fun x y ↦ occupation x (a (x : AddCircle L)) y)).map
        ((↑) : ℝ → AddCircle L) = ENNReal.ofReal (∫ x, (a x : ℝ) ∂μ) • AddCircle.haarAddCircle) :
    ∃ μ : Measure (AddCircle L), IsFiniteMeasure μ ∧ μ univ = ENNReal.ofReal L ∧
      wrappedTransition L a ha ∘ₘ μ = μ ∧ μ ≤ (12 : ℝ≥0∞) • volume ∧
      volume ≤ (384 : ℝ≥0∞) • μ := by
  obtain ⟨μ, hprob, hstat⟩ := wrapped_stationary L a ha hav
  let q : ℝ →+ AddCircle L := QuotientAddGroup.mk' (AddSubgroup.zmultiples L)
  have hq : Measurable q := AddCircle.measurable_mk'
  let ν := μ.map (circleRep L)
  let v (x : ℝ) := a (q x)
  have hmap : ν.map q = μ := map_wrap_rep μ
  have hv (x : AddCircle L) : a x ≠ 0 := ((hav x).1.trans_lt' zero_lt_one).ne'
  have hs : (mixDensity ν (fun x y ↦ gaussianPDFReal x (v x) y)).map q = ν.map q :=
    (wrap_mixDensity_step L μ a ha hv).trans (hstat.trans hmap.symm)
  let A := ∫ x, (a x : ℝ) ∂μ
  have hi : Integrable (fun x ↦ (a x : ℝ)) μ := Integrable.of_bound
      (NNReal.continuous_coe.measurable.comp ha).aestronglyMeasurable 4
      (ae_of_all _ fun x ↦ by simpa using (show (a x : ℝ) ≤ 4 from (hav x).2))
  have hA₁ : 1 ≤ A := by
    simpa only [integral_const, probReal_univ, one_smul] using
      (integral_mono (μ := μ) (f := fun _ ↦ (1:ℝ)) (integrable_const _) hi
        fun x ↦ (show 1 ≤ (a x : ℝ) from (hav x).1))
  have hA₄ : A ≤ 4 := by
    simpa only [integral_const, probReal_univ, one_smul] using
      (integral_mono (μ := μ) (g := fun _ ↦ (4:ℝ)) hi (integrable_const _)
        fun x ↦ (show (a x : ℝ) ≤ 4 from (hav x).2))
  have hA₁' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal A := by simpa using ENNReal.ofReal_le_ofReal hA₁
  have hA₄' : ENNReal.ofReal A ≤ (4 : ℝ≥0∞) := by simpa using ENNReal.ofReal_le_ofReal hA₄
  have hocc : (mixDensity ν (fun x y ↦ occupation x (v x) y)).map q =
      ENNReal.ofReal A • AddCircle.haarAddCircle :=
    hOccupation μ hprob hstat
  obtain ⟨hu, hl⟩ := wrapped_invariant_bounds q hq ν AddCircle.haarAddCircle v
      (fun x ↦ (hav (q x)).1) (fun x ↦ (hav (q x)).2) hs _ hA₁' hA₄' hocc
  rw [hmap] at hu hl
  let c := ENNReal.ofReal L
  refine ⟨c • μ, ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩,
    by simp [c], by rw [Measure.comp_smul, hstat], ?_, ?_⟩
  · rw [AddCircle.volume_eq_smul_haarAddCircle, smul_comm (12 : ℝ≥0∞)]
    exact fun s ↦ mul_le_mul_right (hu s) c
  · rw [AddCircle.volume_eq_smul_haarAddCircle, smul_comm (384 : ℝ≥0∞)]
    exact fun s ↦ mul_le_mul_right (hl s) c

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GaussianWalk

/-- The spatial Fourier transform evaluated at negative frequency; the variance factor
and the translation factor are separated. -/
theorem transition_charFun (x ξ : ℝ) (v : ℝ≥0) :
    charFun (gaussianReal x v) (-ξ) =
      Complex.exp (-(ξ : ℂ) * x * Complex.I) *
        Complex.exp (-((ξ : ℂ) ^ 2 / 2) * (v : ℝ)) := by
  rw [charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- For a nonnegative integration horizon the Fourier transform of the integrated
Gaussian increment is a multiple of the characteristic-function defect.
Written as an iterated integral, this holds including horizons equal to zero. -/
theorem integrated_gaussian_charFun (x ξ : ℝ) (hξ : ξ ≠ 0) (a : ℝ≥0) :
    (∫ t : ℝ in 0..(a : ℝ), charFun (gaussianReal x (1 + t.toNNReal)) (-ξ)) =
      (Complex.exp (-((ξ : ℂ) ^ 2 / 2)) / ((ξ : ℂ) ^ 2 / 2)) *
        (Complex.exp (-(ξ : ℂ) * x * Complex.I) - charFun (gaussianReal x a) (-ξ)) := by
  let d : ℂ := (ξ : ℂ) ^ 2 / 2
  have hd : d ≠ 0 := by dsimp [d]; exact div_ne_zero (pow_ne_zero _ (by exact_mod_cast hξ)) (by norm_num)
  let z := Complex.exp (-(ξ : ℂ) * x * Complex.I)
  calc
    _ = ∫ t : ℝ in 0..(a : ℝ),
        (z * Complex.exp (-d)) * Complex.exp ((-d) * t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le a.coe_nonneg] at ht
      dsimp only
      rw [transition_charFun]
      simp only [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal t ht.1, Complex.ofReal_add,
        Complex.ofReal_one]
      change z * Complex.exp (-d * (1 + (t : ℂ))) = _
      rw [show -d * (1 + (t : ℂ)) = -d + (-d * t) by ring, Complex.exp_add]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex (neg_ne_zero.mpr hd),
        transition_charFun]
      change z * Complex.exp (-d) *
          ((Complex.exp (-d * (a : ℝ)) - Complex.exp (-d * ((0 : ℝ) : ℂ))) / -d) =
        Complex.exp (-d) / d * (z - z * Complex.exp (-d * (a : ℝ)))
      push_cast
      simp only [mul_zero, Complex.exp_zero]
      field_simp
      ring

/-- Passing a real Gaussian to the circle leaves every circle-frequency coefficient
equal to the corresponding real Gaussian characteristic function. -/
theorem wrapped_gaussian_fourier {L : ℝ} (n : ℤ) (x : ℝ) (v : ℝ≥0) :
    (∫ y : AddCircle L, fourier (-n) y
      ∂(gaussianReal x v).map ((↑) : ℝ → AddCircle L)) =
    charFun (gaussianReal x v) (-(2 * Real.pi * (n : ℝ) / L)) := by
  rw [integral_map AddCircle.measurable_mk'.aemeasurable
    (fourier (-n)).continuous.aestronglyMeasurable, charFun_apply_real]
  apply integral_congr_ae
  filter_upwards with y
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- Integrating the Gaussian potential's nonzero mode against any stationary law
of the wrapped walk gives exactly zero. The transition law can use any real lifts
of the circle points and any nonnegative variances. -/
theorem stationary_wrapped_integrated_mode {L : ℝ} (hL : 0 < L) (n : ℤ) (hn : n ≠ 0)
    (μ : Measure (AddCircle L)) [IsFiniteMeasure μ] (κ : Kernel (AddCircle L) (AddCircle L))
    (hstat : κ ∘ₘ μ = μ) (lift : AddCircle L → ℝ)
    (hlift : ∀ x, (lift x : AddCircle L) = x) (a : AddCircle L → ℝ≥0)
    (hκ : ∀ x, κ x = (gaussianReal (lift x) (a x)).map ((↑) : ℝ → AddCircle L)) :
    ∫ x, (∫ t : ℝ in 0..(a x : ℝ),
      ∫ y : AddCircle L, fourier (-n) y
        ∂(gaussianReal (lift x) (1 + t.toNNReal)).map ((↑) : ℝ → AddCircle L)) ∂μ = 0 := by
  let ξ : ℝ := 2 * Real.pi * n / L
  have hξ : ξ ≠ 0 := by
    dsimp [ξ]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (by exact_mod_cast hn)) hL.ne'
  let f := (fourier (-n) : C(AddCircle L, ℂ))
  have hf : Integrable f μ := Integrable.of_bound f.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => (Circle.norm_coe _).le)
  have hcomp : (κ ∘ₖ Kernel.const Unit μ) () = μ :=
    (Measure.comp_eq_comp_const_apply (κ := κ) (μ := μ)).symm.trans hstat
  have hc : Integrable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by rwa [hcomp]
  have hinner : Integrable (fun x => ∫ y, f y ∂κ x) μ := by
    simpa only [Kernel.const_apply] using hc.integral_comp
  have hid : ∫ y, f y ∂μ = ∫ x, ∫ y, f y ∂κ x ∂μ := by
    simpa only [hcomp, Kernel.const_apply] using Kernel.integral_comp hc
  have hphase (x : AddCircle L) :
      Complex.exp (-(ξ : ℂ) * lift x * Complex.I) = f x := by
    change _ = fourier (-n) x
    rw [← hlift x, fourier_coe_apply, hlift]
    congr 1
    dsimp [ξ]
    push_cast
    ring
  simp_rw [wrapped_gaussian_fourier]
  change (∫ x, (∫ t : ℝ in 0..(a x : ℝ),
    charFun (gaussianReal (lift x) (1 + t.toNNReal)) (-ξ)) ∂μ) = 0
  simp_rw [integrated_gaussian_charFun _ _ hξ]
  have htrans (x : AddCircle L) :
      charFun (gaussianReal (lift x) (a x)) (-ξ) = ∫ y, f y ∂κ x := by
    rw [hκ]
    exact (wrapped_gaussian_fourier n _ _).symm
  simp_rw [hphase, htrans]
  rw [integral_const_mul, integral_sub hf hinner, hid, sub_self, mul_zero]

end GaussianWalk

end

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace GaussianWalk

private noncomputable def integrateCircle {L : ℝ} [Fact (0 < L)]
    (μ : Measure (AddCircle L)) [IsFiniteMeasure μ] : C(AddCircle L, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

private theorem integrateCircle_apply {L : ℝ} [Fact (0 < L)]
    (μ : Measure (AddCircle L)) [IsFiniteMeasure μ] (f : C(AddCircle L, ℂ)) :
    integrateCircle μ f = ∫ x, f x ∂μ := by
  change L1.integralCLM' ℂ (ContinuousMap.toLp 1 μ ℂ f) = _
  rw [← L1.integral_eq', L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (μ := μ) f)

/-- Any finite measure on the circle is determined by its Fourier moments. -/
theorem circle_measure_ext_fourier {L : ℝ} [Fact (0 < L)]
    (μ ν : Measure (AddCircle L)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℤ, ∫ x, fourier n x ∂μ = ∫ x, fourier n x ∂ν) :
    μ = ν := by
  have hd : Dense (Submodule.span ℂ (Set.range (@fourier L)) : Set C(AddCircle L, ℂ)) := by
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr span_fourier_closure_eq_top
  have he : integrateCircle μ = integrateCircle ν := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨n, rfl⟩
    simpa only [integrateCircle_apply] using h n
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : C(AddCircle L, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hh := DFunLike.congr_fun he g
  simp only [integrateCircle_apply] at hh
  change (∫ x, ((f x : ℝ) : ℂ) ∂μ) = ∫ x, ((f x : ℝ) : ℂ) ∂ν at hh
  simpa only [integral_complex_ofReal, Complex.ofReal_inj] using hh

/-- The mass-one Haar law has zero moments at every nonzero circle frequency. -/
theorem haar_fourier_nonzero {L : ℝ} [Fact (0 < L)] (n : ℤ) (hn : n ≠ 0) :
    (∫ x : AddCircle L, fourier n x ∂AddCircle.haarAddCircle) = 0 := by
  have h := congrFun (fourierCoeff_fourier (T := L) 0) (-n)
  simpa only [fourierCoeff, neg_neg, fourier_zero, smul_eq_mul, mul_one,
    Pi.single_eq_of_ne (neg_ne_zero.mpr hn)] using h

/-- Vanishing of every nonzero Fourier coefficient identifies the measure, including
its normalization in terms of its total mass. -/
theorem eq_smul_haar_of_fourier {L : ℝ} [Fact (0 < L)]
    (μ : Measure (AddCircle L)) [IsFiniteMeasure μ]
    (h : ∀ n : ℤ, n ≠ 0 → (∫ x, fourier n x ∂μ) = 0) :
    μ = μ Set.univ • AddCircle.haarAddCircle := by
  let c := (μ Set.univ).toNNReal
  have hc : (c : ℝ≥0∞) = μ Set.univ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  rw [← hc]
  change μ = c • AddCircle.haarAddCircle
  apply circle_measure_ext_fourier
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [fourier_zero, integral_const]
    congr 1
    simp [Measure.real, c]
  · rw [integral_smul_nnreal_measure, haar_fourier_nonzero n hn, smul_zero, h n hn]

end GaussianWalk

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace GaussianWalk

/-- The product of the starting measure with Lebesgue time, restricted to
the subgraph of the state-dependent nonnegative integration horizon. -/
noncomputable def subgraphTime {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a : X → ℝ≥0) (A : ℝ≥0) : Measure (X × ℝ) :=
  (μ.prod (volume.restrict (Ioc (0 : ℝ) A))).restrict {p | p.2 ∈ Ioc 0 (a p.1 : ℝ)}

instance {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (a : X → ℝ≥0) (A : ℝ≥0) : IsFiniteMeasure (subgraphTime μ a A) := by
  unfold subgraphTime
  infer_instance

/-- Fubini for the time measure over a measurable subgraph, in the form used by
the integrated Gaussian kernel. -/
theorem integral_subgraphTime {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [IsFiniteMeasure μ] (a : X → ℝ≥0) (ha : Measurable a)
    (A : ℝ≥0) (hA : ∀ x, a x ≤ A) (g : X × ℝ → E)
    (hg : Integrable g (μ.prod (volume.restrict (Ioc (0 : ℝ) A)))) :
    (∫ p, g p ∂subgraphTime μ a A) = ∫ x, (∫ t in 0..(a x : ℝ), g (x,t)) ∂μ := by
  let D : Set (X × ℝ) := {p | p.2 ∈ Ioc 0 (a p.1 : ℝ)}
  have hD : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp (ha.comp measurable_fst)))
  change (∫ p in D, g p ∂μ.prod (volume.restrict (Ioc (0 : ℝ) A))) = _
  rw [← integral_indicator hD, integral_prod _ (hg.indicator hD)]
  apply integral_congr_ae
  filter_upwards with x
  have hi : (fun t => D.indicator g (x,t)) = (Ioc 0 (a x : ℝ)).indicator (fun t => g (x,t)) := by
    ext t
    by_cases ht : t ∈ Ioc 0 (a x : ℝ)
    · simp only [indicator_of_mem ht, indicator_of_mem (show (x,t) ∈ D from ht)]
    · simp only [indicator_of_notMem ht, indicator_of_notMem (show (x,t) ∉ D from ht)]
  rw [hi, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (a x).coe_nonneg,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right (show (a x : ℝ) ≤ A from hA x))]

/-- Wrap the Gaussian of variance 1+t at a lifted starting point. -/
noncomputable def wrappedHeat {L : ℝ} (lift : AddCircle L → ℝ) (hl : Measurable lift) :
    Kernel (AddCircle L × ℝ) (AddCircle L) :=
  ⟨fun p => (gaussianReal (lift p.1) (1 + p.2.toNNReal)).map ((↑) : ℝ → AddCircle L),
   (Measure.measurable_map _ AddCircle.measurable_mk').comp
     (measurable_gaussianReal.comp ((hl.comp measurable_fst).prodMk (by fun_prop)))⟩

instance {L : ℝ} (lift : AddCircle L → ℝ) (hl : Measurable lift) :
    IsMarkovKernel (wrappedHeat lift hl) where
  isProbabilityMeasure _ := Measure.isProbabilityMeasure_map AddCircle.measurable_mk'.aemeasurable

/-- The circle-valued Gaussian occupation measure with variance starting at one. -/
noncomputable def wrappedOccupation {L : ℝ} (μ : Measure (AddCircle L))
    (lift : AddCircle L → ℝ) (hl : Measurable lift) (a : AddCircle L → ℝ≥0) (A : ℝ≥0) :=
  wrappedHeat lift hl ∘ₘ subgraphTime μ a A

instance {L : ℝ} (μ : Measure (AddCircle L)) [IsFiniteMeasure μ]
    (lift : AddCircle L → ℝ) (hl : Measurable lift) (a : AddCircle L → ℝ≥0) (A : ℝ≥0) :
    IsFiniteMeasure (wrappedOccupation μ lift hl a A) := by
  unfold wrappedOccupation
  infer_instance

theorem integral_wrappedOccupation {L : ℝ} (μ : Measure (AddCircle L)) [IsFiniteMeasure μ]
    (lift : AddCircle L → ℝ) (hl : Measurable lift) (a : AddCircle L → ℝ≥0) (ha : Measurable a)
    (A : ℝ≥0) (hA : ∀ x, a x ≤ A) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : AddCircle L → E) (hf : StronglyMeasurable f) (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ y, f y ∂wrappedOccupation μ lift hl a A) = ∫ x, (∫ t in 0..(a x : ℝ),
      ∫ y, f y ∂(gaussianReal (lift x) (1+t.toNNReal)).map ((↑) : ℝ → AddCircle L)) ∂μ := by
  let ρ := subgraphTime μ a A
  let η := wrappedHeat lift hl
  have hi : Integrable f (η ∘ₘ ρ) := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)
  rw [Measure.comp_eq_comp_const_apply] at hi
  change (∫ y, f y ∂η ∘ₘ ρ) = _
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hi, Kernel.const_apply]
  apply integral_subgraphTime μ a ha A hA
  refine Integrable.of_bound hf.integral_kernel.aestronglyMeasurable C (ae_of_all _ fun p => ?_)
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := η p) (ae_of_all _ hb))

end GaussianWalk

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace GaussianWalk

/-- Integrating the time-extended Gaussian transition from a stationary measure
gives a constant multiple of the mass-one Haar measure on the circle. Its mass
is exactly the mean integration horizon against the stationary starting measure. -/
theorem stationary_wrappedOccupation_eq {L : ℝ} [hL : Fact (0 < L)]
    (μ : Measure (AddCircle L)) [IsFiniteMeasure μ] (κ : Kernel (AddCircle L) (AddCircle L))
    (hstat : κ ∘ₘ μ = μ) (lift : AddCircle L → ℝ) (hl : Measurable lift)
    (hlift : ∀ x, (lift x : AddCircle L) = x) (a : AddCircle L → ℝ≥0) (ha : Measurable a)
    (A : ℝ≥0) (hA : ∀ x, a x ≤ A)
    (hκ : ∀ x, κ x = (gaussianReal (lift x) (a x)).map ((↑) : ℝ → AddCircle L)) :
    wrappedOccupation μ lift hl a A =
      ENNReal.ofReal (∫ x, (a x : ℝ) ∂μ) • AddCircle.haarAddCircle := by
  let ν := wrappedOccupation μ lift hl a A
  have hn : ∀ n : ℤ, n ≠ 0 → (∫ x, fourier n x ∂ν) = 0 := by
    intro n hn
    rw [show n = -(-n) by simp]
    apply Eq.trans (integral_wrappedOccupation μ lift hl a ha A hA (fourier (-(-n)))
      (fourier (-(-n))).continuous.stronglyMeasurable 1 (fun x => (Circle.norm_coe _).le))
    exact stationary_wrapped_integrated_mode hL.out (-n) (neg_ne_zero.mpr hn) μ κ hstat lift hlift a hκ
  have hmass := integral_wrappedOccupation μ lift hl a ha A hA (fun _ => (1 : ℝ))
    stronglyMeasurable_const 1 (fun _ => by simp)
  have hreal : ν.real univ = ∫ x, (a x : ℝ) ∂μ := by
    have hunit (m : ℝ) (v : ℝ≥0) :
        ((gaussianReal m v).map ((↑) : ℝ → AddCircle L)).real univ = 1 := by
      let : IsProbabilityMeasure ((gaussianReal m v).map ((↑) : ℝ → AddCircle L)) :=
        Measure.isProbabilityMeasure_map AddCircle.measurable_mk'.aemeasurable
      exact probReal_univ
    simpa [ν, intervalIntegral.integral_const, hunit] using hmass
  have hmeasure : ν univ = ENNReal.ofReal (∫ x, (a x : ℝ) ∂μ) := by
    rw [← hreal, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact (eq_smul_haar_of_fourier ν hn).trans (by rw [hmeasure])

/-- Uniform ellipticity places the normalization of stationary occupation between one
and four for an initial probability measure. -/
theorem occupation_mass_bounds {L : ℝ} (μ : Measure (AddCircle L)) [IsProbabilityMeasure μ]
    (a : AddCircle L → ℝ≥0) (ha : Measurable a) (hl : ∀ x, 1 ≤ a x) (hu : ∀ x, a x ≤ 4) :
    1 ≤ ENNReal.ofReal (∫ x, (a x : ℝ) ∂μ) ∧ ENNReal.ofReal (∫ x, (a x : ℝ) ∂μ) ≤ 4 := by
  have hi : Integrable (fun x => (a x : ℝ)) μ :=
    Integrable.of_bound (NNReal.continuous_coe.measurable.comp ha).aestronglyMeasurable 4
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (a x).coe_nonneg]; exact hu x)
  have hlo : (1 : ℝ) ≤ ∫ x, (a x : ℝ) ∂μ := by
    simpa using integral_mono (μ := μ) (integrable_const (1 : ℝ)) hi
      (fun x => show (1 : ℝ) ≤ a x from hl x)
  have hhi : (∫ x, (a x : ℝ) ∂μ) ≤ (4 : ℝ) := by
    simpa using integral_mono (μ := μ) hi (integrable_const (4 : ℝ))
      (fun x => show (a x : ℝ) ≤ 4 from hu x)
  constructor
  · simpa using ENNReal.ofReal_le_ofReal hlo
  · exact (ENNReal.ofReal_le_ofReal hhi).trans_eq (by norm_num)

end GaussianWalk

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace GaussianPass

theorem occupation_ofReal (x y : ℝ) (v : ℝ≥0) :
    ENNReal.ofReal (occupation x v y) = ∫⁻ t in Ioc 0 (v:ℝ), gaussianPDF x (1+t.toNNReal) y := by
  unfold occupation
  rw [intervalIntegral.integral_of_le v.coe_nonneg]
  apply ofReal_integral_eq_lintegral_ofReal
  · have h : Continuous (fun t : ℝ ↦ gaussianPDFReal x (1 + t.toNNReal) y) := by
      unfold gaussianPDFReal
      simp only [NNReal.coe_add, NNReal.coe_one]
      fun_prop (disch := intros; positivity)
    exact (h.intervalIntegrable 0 v).1
  · exact ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg ..

theorem measurable_occupation_ofReal {X : Type*} [MeasurableSpace X]
    (m y : X → ℝ) (v : X → ℝ≥0) (hm : Measurable m) (hy : Measurable y) (hv : Measurable v) :
    Measurable (fun x ↦ ENNReal.ofReal (occupation (m x) (v x) (y x))) := by
  let D : Set (X × ℝ) := {p | p.2 ∈ Ioc 0 (v p.1 : ℝ)}
  have hD : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp (hv.comp measurable_fst)))
  let g (p : X × ℝ) := gaussianPDF (m p.1) (1 + p.2.toNNReal) (y p.1)
  have hg : Measurable g := measurable_uncurry_gaussianPDF.comp
    ((hm.comp measurable_fst).prodMk ((by fun_prop : Measurable (fun p : X × ℝ ↦ 1+p.2.toNNReal)).prodMk
    (hy.comp measurable_fst)))
  have eq : (fun x ↦ ENNReal.ofReal (occupation (m x) (v x) (y x))) =
      (fun x ↦ ∫⁻ t, D.indicator g (x,t)) := by
    funext x
    rw [occupation_ofReal, ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ Ioc 0 (v x : ℝ)
    · simp only [indicator_of_mem ht, indicator_of_mem (show (x,t) ∈ D from ht)]
      rfl
    · simp only [indicator_of_notMem ht, indicator_of_notMem (show (x,t) ∉ D from ht)]
  rw [eq]
  exact (hg.indicator hD).lintegral_prod_right'

theorem occupation_time_space (s : Set ℝ) (x : ℝ) (v : ℝ≥0) :
    (∫⁻ y in s, ENNReal.ofReal (occupation x v y)) =
      ∫⁻ t in Ioc 0 (v:ℝ), gaussianReal x (1+t.toNNReal) s := by
  have hn (t : ℝ) : 1+t.toNNReal ≠ 0 := by positivity
  simp_rw [occupation_ofReal, fun t ↦ gaussianReal_apply x (hn t) s]
  apply lintegral_lintegral_swap
  exact (measurable_uncurry_gaussianPDF.comp (measurable_const.prodMk
    ((by fun_prop : Measurable (fun p : ℝ × ℝ ↦ 1+p.2.toNNReal)).prodMk measurable_fst))).aemeasurable

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set GaussianWalk
open scoped NNReal ENNReal
namespace GaussianPass

private theorem lintegral_subgraph {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (a : X → ℝ≥0) (ha : Measurable a) (A : ℝ≥0)
    (hA : ∀ x, a x ≤ A) (g : X × ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p, g p ∂subgraphTime μ a A) = ∫⁻ x, (∫⁻ t in Ioc 0 (a x : ℝ), g (x,t)) ∂μ := by
  let D : Set (X × ℝ) := {p | p.2 ∈ Ioc 0 (a p.1 : ℝ)}
  have hD : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp (ha.comp measurable_fst)))
  change (∫⁻ p in D, g p ∂μ.prod (volume.restrict (Ioc (0 : ℝ) A))) = _
  rw [← lintegral_indicator hD, lintegral_prod _ (hg.indicator hD).aemeasurable]
  apply lintegral_congr
  intro x
  have hi : (fun t => D.indicator g (x,t)) = (Ioc 0 (a x : ℝ)).indicator (fun t => g (x,t)) := by
    funext t
    by_cases ht : t ∈ Ioc 0 (a x : ℝ)
    · simp only [indicator_of_mem ht, indicator_of_mem (show (x,t) ∈ D from ht)]
    · simp only [indicator_of_notMem ht, indicator_of_notMem (show (x,t) ∉ D from ht)]
  rw [hi, lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right (show (a x : ℝ) ≤ A from hA x))]

/-- Identify the wrapped image of the occupation density with the occupation
measure constructed by integrating time and the Gaussian Markov kernel. -/
theorem wrap_mixDensity_occupation {L : ℝ} (μ : Measure (AddCircle L)) [IsFiniteMeasure μ]
    (rep : AddCircle L → ℝ) (hrep : Measurable rep) (hright : ∀ z, (rep z : AddCircle L) = z)
    (a : AddCircle L → ℝ≥0) (ha : Measurable a) (hA : ∀ z, a z ≤ 4) :
    (mixDensity (μ.map rep) (fun x y ↦ occupation x (a (x : AddCircle L)) y)).map
      ((↑) : ℝ → AddCircle L) = wrappedOccupation μ rep hrep a 4 := by
  ext s hs
  let q : ℝ → AddCircle L := (↑)
  have hq : Measurable q := AddCircle.measurable_mk'
  let F (x y : ℝ) := ENNReal.ofReal (occupation x (a (q x)) y)
  have hF : Measurable (fun p : ℝ × ℝ ↦ F p.1 p.2) :=
    measurable_occupation_ofReal _ _ _ measurable_fst measurable_snd ((ha.comp hq).comp measurable_fst)
  have h := lintegral_subgraph μ a ha 4 hA (fun p ↦ wrappedHeat rep hrep p s)
    ((wrappedHeat rep hrep).measurable_coe hs)
  rw [wrappedOccupation, Measure.bind_apply hs (wrappedHeat rep hrep).aemeasurable, h,
    Measure.map_apply hq hs, mixDensity, withDensity_apply _ (hq hs)]
  change (∫⁻ y in q ⁻¹' s, ∫⁻ x, F x y ∂μ.map rep) = _
  rw [lintegral_lintegral_swap (f := fun y x ↦ F x y) (μ := volume.restrict (q ⁻¹' s)) (ν := μ.map rep) (hF.comp measurable_swap).aemeasurable,
    lintegral_map (hF.lintegral_prod_right' (ν := volume.restrict (q ⁻¹' s))) hrep]
  refine lintegral_congr fun x ↦ ?_
  change (∫⁻ y in q ⁻¹' s, ENNReal.ofReal (occupation (rep x) (a (rep x : AddCircle L)) y)) =
    ∫⁻ t in Ioc 0 (a x : ℝ), ((gaussianReal (rep x) (1+t.toNNReal)).map q) s
  rw [hright, occupation_time_space]
  simp_rw [Measure.map_apply hq hs]

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory

namespace GaussianPass

/-- Every wrapped walk has a stationary measure of mass L with ellipticity
constants independent of L and independent of its measurable variance profile. -/
theorem bounded_wrapped_stationary (L : ℝ) [hL : Fact (0 < L)]
    (a : AddCircle L → ℝ≥0) (ha : Measurable a) (hav : ∀ x, a x ∈ Icc 1 4) :
    ∃ μ : Measure (AddCircle L), IsFiniteMeasure μ ∧ μ univ = ENNReal.ofReal L ∧
      wrappedTransition L a ha ∘ₘ μ = μ ∧ μ ≤ (12 : ℝ≥0∞) • volume ∧
      volume ≤ (384 : ℝ≥0∞) • μ := by
  apply bounded_wrapped_stationary_of_occupation L a ha hav
  intro μ hprob hstat
  exact
    (wrap_mixDensity_occupation μ (circleRep L) (measurable_circleRep L) (wrap_circleRep L)
      a ha (fun x ↦ (hav x).2)).trans
    (GaussianWalk.stationary_wrappedOccupation_eq μ (wrappedTransition L a ha) hstat
      _ (measurable_circleRep L) (wrap_circleRep L) a ha 4 (fun x ↦ (hav x).2) (wrappedTransition_apply L a ha))

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace GaussianPass

/-- Repeat a measure on the line by all period translations. -/
noncomputable def repeatMeasure (L : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  Measure.sum fun k : ℤ ↦ μ.map (fun x ↦ x + k • L)

theorem lintegral_repeatMeasure (L : ℝ) (μ : Measure ℝ) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ x, f x ∂repeatMeasure L μ = ∫⁻ x, ∑' k : ℤ, f (x + k • L) ∂μ := by
  rw [repeatMeasure, lintegral_sum_measure, lintegral_tsum (μ := μ) (f := fun (k : ℤ) (x : ℝ) ↦ f (x + k • L))
    (fun k : ℤ ↦ (hf.comp (measurable_id.add_const (k • L))).aemeasurable)]
  exact tsum_congr fun k ↦ lintegral_map hf (measurable_id.add_const (k • L))

/-- Summing translates of a test function gives the same value at every
representative of a circle point. -/
theorem sum_translates_eq {L x y : ℝ} (h : (x : AddCircle L) = (y : AddCircle L))
    (f : ℝ → ℝ≥0∞) : (∑' k : ℤ, f (x + k • L)) = ∑' k : ℤ, f (y + k • L) := by
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp h)
  calc
    (∑' k : ℤ, f (x + k • L)) = ∑' k : ℤ, f (y + (j+k) • L) := by
      congr 1
      funext k
      rw [add_smul, hj]
      congr 1
      abel
    _ = ∑' k : ℤ, f (y + k • L) := (Equiv.addLeft j).tsum_eq (fun k ↦ f (y + k • L))

/-- Repeating a measure only depends on its image on the quotient circle. -/
theorem repeatMeasure_congr {L : ℝ} [Fact (0 < L)] (μ ν : Measure ℝ)
    (h : μ.map ((↑) : ℝ → AddCircle L) = ν.map ((↑) : ℝ → AddCircle L)) :
    repeatMeasure L μ = repeatMeasure L ν := by
  apply Measure.ext_of_lintegral
  intro f hf
  let rep (z : AddCircle L) : ℝ := (AddCircle.measurableEquivIoc L 0 z).val
  have hm : Measurable rep := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc L 0).measurable
  let F (z : AddCircle L) := ∑' k : ℤ, f (rep z + k • L)
  have hF : Measurable F := Measurable.tsum fun k ↦ hf.comp (hm.add_const _)
  have he (x : ℝ) : (∑' k : ℤ, f (x + k • L)) = F (x : AddCircle L) := by
    refine sum_translates_eq ?_ f
    exact AddCircle.coe_equivIoc.symm
  simp only [lintegral_repeatMeasure L _ f hf, he]
  rw [← lintegral_map hF AddCircle.measurable_mk', ← lintegral_map hF AddCircle.measurable_mk', h]

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal
namespace GaussianPass

theorem repeatMeasure_smul (L : ℝ) (c : ℝ≥0∞) (μ : Measure ℝ) :
    repeatMeasure L (c • μ) = c • repeatMeasure L μ := by
  ext s hs
  simp only [repeatMeasure, Measure.sum_apply _ hs, Measure.smul_apply, Measure.map_smul,
    smul_eq_mul, ENNReal.tsum_mul_left]

theorem repeatMeasure_mono (L : ℝ) {μ ν : Measure ℝ} (h : μ ≤ ν) :
    repeatMeasure L μ ≤ repeatMeasure L ν := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  simp only [repeatMeasure, Measure.sum_apply _ hs]
  exact ENNReal.tsum_le_tsum (fun k ↦ Measure.map_mono h (measurable_id.add_const (k • L)) s)

instance sFinite_repeatMeasure (L : ℝ) (μ : Measure ℝ) [SFinite μ] : SFinite (repeatMeasure L μ) := by
  unfold repeatMeasure
  infer_instance

theorem repeatMeasure_cell {L : ℝ} (hL : 0 < L) :
    repeatMeasure L (volume.restrict (Ioc 0 L)) = volume := by
  let cell (n : ℤ) := Ioc (n • L) ((n+1) • L)
  have hh (n : ℤ) : (volume.restrict (Ioc 0 L)).map (fun x ↦ x + n • L) =
      volume.restrict (cell n) := by
    have hpre : (fun x : ℝ ↦ x + n • L) ⁻¹' cell n = Ioc 0 L := by
      ext x
      simp only [cell, Set.mem_preimage, Set.mem_Ioc, add_smul, one_smul]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rw [← hpre, ← Measure.restrict_map (μ := volume) (f := fun x : ℝ ↦ x + n • L) (s := cell n) (measurable_id.add_const _) measurableSet_Ioc,
      Measure.IsAddRightInvariant.map_add_right_eq_self]
  have hd : Pairwise (Disjoint on cell) := by
    have ordered {i j : ℤ} (hij : i < j) : Disjoint (cell i) (cell j) := by
      apply Ioc_disjoint_Ioc_of_le
      simp only [zsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+1 ≤ j by omega)) hL.le
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact ordered h
    · exact (ordered h).symm
  unfold repeatMeasure
  simp_rw [hh]
  rw [← Measure.restrict_iUnion hd (fun _ ↦ measurableSet_Ioc), iUnion_Ioc_zsmul hL, Measure.restrict_univ]

/-- The full periodic lift of Lebesgue measure on the circle is Lebesgue
measure on the line. -/
theorem repeatMeasure_circle_volume (L : ℝ) [hL : Fact (0 < L)] :
    repeatMeasure L ((volume : Measure (AddCircle L)).map (circleRep L)) = volume := by
  refine (repeatMeasure_congr _ _ ?_).trans (repeatMeasure_cell hL.out)
  rw [map_wrap_rep]
  simpa using (AddCircle.measurePreserving_mk L 0).map_eq.symm

/-- Uniform upper and lower measure bounds survive lifting from the circle. -/
theorem repeatMeasure_bounds (L : ℝ) [Fact (0 < L)] (μ : Measure (AddCircle L)) (c B : ℝ≥0∞)
    (hl : c • volume ≤ μ) (hu : μ ≤ B • volume) :
    c • volume ≤ repeatMeasure L (μ.map (circleRep L)) ∧
      repeatMeasure L (μ.map (circleRep L)) ≤ B • volume := by
  have hlo := repeatMeasure_mono L (Measure.map_mono hl (measurable_circleRep L))
  have hup := repeatMeasure_mono L (Measure.map_mono hu (measurable_circleRep L))
  rw [Measure.map_smul, repeatMeasure_smul, repeatMeasure_circle_volume] at hlo hup
  exact ⟨hlo,hup⟩

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace GaussianPass

theorem mixDensity_gaussian_apply (μ : Measure ℝ) [SFinite μ] (a : ℝ → ℝ≥0)
    (ha : Measurable a) (hv : ∀ x, a x ≠ 0) {s : Set ℝ} (hs : MeasurableSet s) :
    mixDensity μ (fun x y ↦ gaussianPDFReal x (a x) y) s = ∫⁻ x, gaussianReal x (a x) s ∂μ := by
  rw [mixDensity, withDensity_apply _ hs]
  simp_rw [fun x ↦ gaussianReal_apply x (hv x) s]
  change (∫⁻ y in s, ∫⁻ x, gaussianPDF x (a x) y ∂μ) = _
  apply lintegral_lintegral_swap
  exact (measurable_uncurry_gaussianPDF.comp (measurable_snd.prodMk
        ((ha.comp measurable_snd).prodMk measurable_fst))).aemeasurable

/-- One time step at a periodic variance commutes with replication of a
measure, for all Gaussian starting measures and all Borel tests. -/
theorem mixDensity_repeatMeasure (L : ℝ) (μ : Measure ℝ) [SFinite μ]
    (v : ℝ → ℝ≥0) (hv : Measurable v) (hn : ∀ x, v x ≠ 0)
    (hp : ∀ (x : ℝ) (k : ℤ), v (x+k•L) = v x) :
    mixDensity (repeatMeasure L μ) (fun x y ↦ gaussianPDFReal x (v x) y) =
    repeatMeasure L (mixDensity μ (fun x y ↦ gaussianPDFReal x (v x) y)) := by
  ext s hs
  have hrow (t : Set ℝ) (ht : MeasurableSet t) :
      Measurable (fun x ↦ gaussianReal x (v x) t) :=
    (Measure.measurable_coe ht).comp (measurable_gaussianReal.comp (measurable_id.prodMk hv))
  have hshift (x : ℝ) (k : ℤ) :
      gaussianReal (x+k•L) (v (x+k•L)) s = gaussianReal x (v x) ((fun y ↦ y+k•L) ⁻¹' s) := by
    rw [hp, ← gaussianReal_map_add_const (k•L), Measure.map_apply (f := fun y : ℝ ↦ y + k • L) (measurable_id.add_const _) hs]
  rw [mixDensity_gaussian_apply _ v hv hn hs, lintegral_repeatMeasure L μ _ (hrow s hs)]
  simp_rw [hshift]
  rw [lintegral_tsum (μ := μ) (f := fun (k : ℤ) x ↦ gaussianReal x (v x) ((fun y ↦ y+k•L) ⁻¹' s))
    (fun k ↦ (hrow _ ((measurable_id.add_const (k•L)) hs)).aemeasurable)]
  rw [repeatMeasure, Measure.sum_apply _ hs]
  apply tsum_congr
  intro k
  rw [Measure.map_apply (f := fun y : ℝ ↦ y + k • L) (measurable_id.add_const _) hs,
    mixDensity_gaussian_apply _ v hv hn (s := (fun y : ℝ ↦ y + k • L) ⁻¹' s) ((measurable_id.add_const _) hs)]

/-- Push stationarity down to one cell, then unfold by all integer translates.
The resulting invariant measure lives on the full real line. -/
theorem periodic_stationary_lift (L : ℝ) [Fact (0 < L)] (μ : Measure (AddCircle L)) [IsFiniteMeasure μ]
    (a : AddCircle L → ℝ≥0) (ha : Measurable a) (hn : ∀ x, a x ≠ 0)
    (hstat : wrappedTransition L a ha ∘ₘ μ = μ) :
    let ν := repeatMeasure L (μ.map (circleRep L))
    ν = volume.withDensity (fun y ↦ ∫⁻ x, gaussianPDF x (a (x : AddCircle L)) y ∂ν) := by
  let q : ℝ → AddCircle L := (↑)
  let v : ℝ → ℝ≥0 := a ∘ q
  have hv : Measurable v := ha.comp AddCircle.measurable_mk'
  have hper (x : ℝ) (k : ℤ) : v (x+k•L) = v x := by
    apply congrArg a
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (by
      rw [add_sub_cancel_left]
      exact AddSubgroup.zsmul_mem_zmultiples L k)
  change repeatMeasure L (μ.map (circleRep L)) =
    mixDensity (repeatMeasure L (μ.map (circleRep L))) (fun x y ↦ gaussianPDFReal x (v x) y)
  rw [mixDensity_repeatMeasure _ _ v hv (fun x ↦ hn (q x)) hper]
  apply repeatMeasure_congr
  rw [map_wrap_rep]
  exact ((wrap_mixDensity_step L μ a ha hn).trans hstat).symm

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace GaussianPass

/-- Reflection in the two spatial arguments leaves the normal density unchanged. -/
theorem gaussianPDFReal_swap (x y : ℝ) (v : ℝ≥0) :
    gaussianPDFReal x v y = gaussianPDFReal y v x := by
  have h : (y-x)^2 = (x-y)^2 := by ring
  simp only [gaussianPDFReal, h]

/-- A bounded sequence of measurable densities has a single subsequence along which
the integrals against *all* real Lebesgue integrable tests converge. -/
theorem subseq_integral_mul {w : ℕ → ℝ → ℝ} {B : ℝ}
    (hm : ∀ n, Measurable (w n)) (hB : 0 ≤ B) (hb : ∀ n x, ‖w n x‖ ≤ B) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ (f : ℝ → ℝ), Integrable f →
      ∃ t : ℝ, Tendsto (fun n ↦ ∫ x, w (s n) x * f x) atTop (𝓝 t) := by
  let : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let E := ℝ →₁[(volume : Measure ℝ)] ℝ
  let v : ∀ n, MemLp (w n) ∞ (volume : Measure ℝ) :=
    fun n ↦ memLp_top_of_bound (hm n).aestronglyMeasurable B (ae_of_all _ (hb n))
  let T := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure ℝ) ∞ 1
  let u : ℕ → WeakDual ℝ E := fun n ↦ StrongDual.toWeakDual (T ((v n).toLp (w n)))
  have hnorm (n : ℕ) : ‖(v n).toLp (w n)‖ ≤ B := by
    rw [Lp.norm_toLp, eLpNorm_exponent_top]
    have H := eLpNormEssSup_le_of_ae_bound (μ := volume) (ae_of_all _ (hb n))
    exact (ENNReal.toReal_le_toReal ((v n).2.ne) ENNReal.ofReal_ne_top).mpr H |>.trans_eq
      (ENNReal.toReal_ofReal hB)
  have ball (n : ℕ) : u n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) (‖T‖ * B) := by
    change dist (T ((v n).toLp (w n))) 0 ≤ ‖T‖ * B
    rw [dist_zero_right]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hnorm n) (norm_nonneg _))
  obtain ⟨ell, _, s, hs, hconv⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ E (0 : StrongDual ℝ E) (‖T‖ * B)) ball
  refine ⟨s, hs, fun f hf ↦ ⟨ell (hf.toL1 f), ?_⟩⟩
  have H := ((WeakDual.eval_continuous (𝕜 := ℝ) (hf.toL1 f)).tendsto ell).comp hconv
  convert H using 1
  ext n
  change _ = T ((v (s n)).toLp (w (s n))) (hf.toL1 f)
  simp only [T, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(v (s n)).coeFn_toLp, hf.coeFn_toL1] with x hx hx'
  change w (s n) x * f x = (((v (s n)).toLp _) x) * ((hf.toL1 f) x)
  rw [hx, hx']

/-- Density of the Gaussian transition from x to y, as a function of the starting
point x. It is integrable even for a merely measurable variance. -/
theorem integrable_gaussian_column {a : ℝ → ℝ≥0} (ha : Measurable a)
    (h₁ : ∀ x, 1 ≤ a x) (h₄ : ∀ x, a x ≤ 4) (y : ℝ) :
    Integrable (fun x ↦ gaussianPDFReal x (a x) y) := by
  apply ((integrable_gaussianPDFReal y 4).const_mul 3).mono'
  · exact (measurable_uncurry_gaussianPDFReal.comp
      (measurable_id.prodMk (ha.prodMk measurable_const))).aestronglyMeasurable
  · refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      ← gaussianPDFReal_swap x y 4]
    exact density_le_three x y (h₁ x) (h₄ x) (by norm_num)

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace GaussianPass

/-- Convert a comparable stationary measure into its everywhere-defined one-step
Gaussian density. This costs only absolute factors in both comparison bounds. -/
theorem canonical_stationary_density (μ : Measure ℝ) [SFinite μ]
    (a : ℝ → ℝ≥0) (ha : Measurable a) (har : ∀ x, a x ∈ Icc 1 4)
    (c B : ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hlo : ENNReal.ofReal c • volume ≤ μ) (hhi : μ ≤ ENNReal.ofReal B • volume)
    (hs : μ = volume.withDensity (fun y ↦ ∫⁻ x, gaussianPDF x (a x) y ∂μ)) :
    ∃ ρ : ℝ → ℝ, Measurable ρ ∧ (∀ y, ρ y ∈ Icc (c/3) (3*B)) ∧
      (∀ y, ρ y = ∫ x, ρ x * gaussianPDFReal x (a x) y) ∧
      μ = volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by
  let K (x y : ℝ) := gaussianPDFReal x (a x) y
  let ρ (y : ℝ) := ∫ x, K x y ∂μ
  have hK (x y : ℝ) : 0 ≤ K x y := gaussianPDFReal_nonneg ..
  have hi (y : ℝ) : Integrable (fun x ↦ K x y) :=
    integrable_gaussian_column ha (fun x ↦ (har x).1) (fun x ↦ (har x).2) y
  have hiμ (y : ℝ) : Integrable (fun x ↦ K x y) μ :=
    ((hi y).smul_measure ENNReal.ofReal_ne_top).mono_measure hhi
  have hmeas : Measurable ρ := by
    have H : StronglyMeasurable (Function.uncurry K) :=
      (measurable_uncurry_gaussianPDFReal.comp
        (measurable_fst.prodMk ((ha.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    exact (H.integral_prod_left (μ := μ)).measurable
  have hρ (y : ℝ) : 0 ≤ ρ y := integral_nonneg fun x ↦ hK x y
  have hrepr : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by
    refine hs.trans (congrArg volume.withDensity ?_)
    funext y
    exact (ofReal_integral_eq_lintegral_ofReal (hiμ y) (ae_of_all _ fun x ↦ hK x y)).symm
  have hbounds (y : ℝ) : ρ y ∈ Icc (c/3) (3*B) := by
    have whi := integral_mono_measure hhi (ae_of_all _ fun x ↦ hK x y)
      ((hi y).smul_measure ENNReal.ofReal_ne_top)
    have wlo := integral_mono_measure hlo (ae_of_all _ fun x ↦ hK x y) (hiμ y)
    simp only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hB,
      ENNReal.toReal_ofReal hc] at whi wlo
    have qlo := integral_mono (integrable_gaussianPDFReal y 1) ((hi y).const_mul 3)
      (fun x ↦ show gaussianPDFReal y 1 x ≤ 3 * K x y by
        rw [gaussianPDFReal_swap y x 1]
        exact density_le_three x y le_rfl (har x).1 ((har x).2.trans (by norm_num)))
    have qhi := integral_mono (hi y) ((integrable_gaussianPDFReal y 4).const_mul 3)
      (fun x ↦ show K x y ≤ 3 * gaussianPDFReal y 4 x by
        rw [gaussianPDFReal_swap y x 4]
        exact density_le_three x y (har x).1 (har x).2 (by norm_num))
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one y (by norm_num : (4:ℝ≥0) ≠ 0),
      mul_one] at qhi
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one y (by norm_num : (1:ℝ≥0) ≠ 0)] at qlo
    constructor
    · change c/3 ≤ ∫ x, K x y ∂μ
      nlinarith [mul_le_mul_of_nonneg_left qlo hc]
    · change (∫ x, K x y ∂μ) ≤ 3*B
      nlinarith [mul_le_mul_of_nonneg_left qhi hB]
  refine ⟨ρ, hmeas, hbounds, ?_, hrepr⟩
  intro y
  calc
    ρ y = ∫ x, K x y ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :=
      congrArg (fun m ↦ ∫ x, K x y ∂m) hrepr
    _ = _ := by
      have hm : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) := ENNReal.measurable_ofReal.comp hmeas
      simpa only [ENNReal.toReal_ofReal (hρ _), smul_eq_mul, K] using
        (integral_withDensity_eq_integral_toReal_smul (μ := (volume : Measure ℝ)) hm
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun x ↦ K x y))
end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

namespace GaussianPass

/-- If bounded stationary densities exist for coefficients which agree on growing
intervals with a measurable coefficient, an invariant density on the line exists
with exactly the same two bounds. The densities are already unfolded onto ℝ. -/
theorem stationary_density_of_approximations
    (a : ℝ → ℝ≥0) (b : ℕ → ℝ → ℝ≥0) (w : ℕ → ℝ → ℝ) (c B : ℝ)
    (hc : 0 ≤ c) (ha : Measurable a) (hb : ∀ n, Measurable (b n))
    (har : ∀ x, a x ∈ Icc 1 4) (hbr : ∀ n x, b n x ∈ Icc 1 4)
    (hagrees : ∀ x, ∀ᶠ n in atTop, b n x = a x)
    (hw : ∀ n, Measurable (w n)) (hwb : ∀ n x, w n x ∈ Icc c B)
    (hs : ∀ n y, w n y = ∫ x, w n x * gaussianPDFReal x (b n x) y) :
    ∃ ρ : ℝ → ℝ, Measurable ρ ∧ (∀ x, ρ x ∈ Icc c B) ∧
      ∀ y, ρ y = ∫ x, ρ x * gaussianPDFReal x (a x) y := by
  have hB := hc.trans ((hwb 0 0).1.trans (hwb 0 0).2)
  have hnorm (n : ℕ) (x : ℝ) : ‖w n x‖ ≤ B := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hc.trans (hwb n x).1)] using (hwb n x).2
  obtain ⟨s, hmono, ht⟩ := subseq_integral_mul hw hB hnorm
  let K (v : ℝ → ℝ≥0) (y x : ℝ) := gaussianPDFReal x (v x) y
  have hKi (v : ℝ → ℝ≥0) (hm : Measurable v) (hr : ∀ x, v x ∈ Icc 1 4) (y : ℝ) :
      Integrable (K v y) := integrable_gaussian_column hm (fun x ↦ (hr x).1) (fun x ↦ (hr x).2) y
  have hK (v : ℝ → ℝ≥0) (hr : ∀ x, v x ∈ Icc 1 4) (y x : ℝ) :
      ‖K v y x‖ ≤ 3 * gaussianPDFReal y 4 x := by
    dsimp only [K]
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg ..)]
    have H := density_le_three x y (hr x).1 (hr x).2 (show (4 : ℝ≥0) ≤ 5 by norm_num)
    rwa [gaussianPDFReal_swap x y 4] at H
  have hi (n : ℕ) (v : ℝ → ℝ≥0) (hm : Measurable v) (hr : ∀ x, v x ∈ Icc 1 4) (y : ℝ) :
      Integrable (fun x ↦ w n x * K v y x) :=
    (hKi v hm hr y).bdd_mul (hw n).aestronglyMeasurable (ae_of_all _ (hnorm n))
  choose ρ hρ using fun y ↦ ht (K a y) (hKi a ha har y)
  have hwlim (y : ℝ) : Tendsto (fun n ↦ w (s n) y) atTop (𝓝 (ρ y)) := by
    let F (n : ℕ) (x : ℝ) := w (s n) x * K (b (s n)) y x - w (s n) x * K a y x
    have Fn (n : ℕ) := hi (s n) (b (s n)) (hb _) (hbr _) y
    have Gn (n : ℕ) := hi (s n) a ha har y
    have H : Tendsto (fun n ↦ ∫ x, F n x) atTop (𝓝 0) := by
      have H' := tendsto_integral_of_dominated_convergence
        (F := F) (f := fun _ : ℝ ↦ (0 : ℝ))
        (fun x ↦ (B*3+B*3)*gaussianPDFReal y 4 x)
        (fun n ↦ ((Fn n).sub (Gn n)).aestronglyMeasurable)
        ((integrable_gaussianPDFReal y 4).const_mul _)
      simp only [integral_zero] at H'
      apply H'
      · intro n
        refine ae_of_all _ fun x ↦ ?_
        have bound (v : ℝ → ℝ≥0) (hr : ∀ z, v z ∈ Icc 1 4) :
            ‖w (s n) x * K v y x‖ ≤ B * (3 * gaussianPDFReal y 4 x) := by
          rw [norm_mul]
          exact mul_le_mul (hnorm _ _) (hK v hr y x) (norm_nonneg _) hB
        exact (norm_sub_le ..).trans <| (add_le_add (bound _ (hbr _)) (bound _ har)).trans_eq (by ring)
      · refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
        filter_upwards [hmono.tendsto_atTop.eventually (hagrees x)] with n hn
        simp [F, K, hn]
    have ident (n : ℕ) : w (s n) y = (∫ x, F n x) + ∫ x, w (s n) x * K a y x := by
      rw [hs, show (∫ x, F n x) = _ from integral_sub (Fn n) (Gn n)]
      dsimp [K]
      abel
    simpa only [← funext ident, zero_add] using H.add (hρ y)
  refine ⟨ρ, measurable_of_tendsto_metrizable (fun n ↦ hw (s n)) (tendsto_pi_nhds.mpr hwlim),
    fun x ↦ isClosed_Icc.mem_of_tendsto (hwlim x) (Eventually.of_forall fun n ↦ hwb (s n) x), ?_⟩
  intro y
  apply tendsto_nhds_unique (hρ y)
  apply tendsto_integral_of_dominated_convergence (fun x ↦ (B*3)*gaussianPDFReal y 4 x)
  · exact fun n ↦ (hi (s n) a ha har y).aestronglyMeasurable
  · exact (integrable_gaussianPDFReal y 4).const_mul _
  · intro n
    refine ae_of_all _ fun x ↦ ?_
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hnorm _ _) (hK a har y x) (norm_nonneg _) hB
  · exact ae_of_all _ fun x ↦ (hwlim x).mul_const _
end GaussianPass

end

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal
namespace GaussianPass

def periodLength (n : ℕ) : ℝ := 2*((n:ℝ)+1)
instance (n : ℕ) : Fact (0 < periodLength n) := ⟨by unfold periodLength; positivity⟩

/-- Use the representative in (−n−1,n+1], so every fixed point of the line
eventually has its original coefficient, including negative starting states. -/
noncomputable def circleVariance (n : ℕ) (a : ℝ → ℝ≥0) (x : AddCircle (periodLength n)) : ℝ≥0 :=
  a ((AddCircle.measurableEquivIoc (periodLength n) (-((n:ℝ)+1)) x).val)

theorem circleVariance_mem (n : ℕ) {a : ℝ → ℝ≥0} (h : ∀ x, a x ∈ Icc 1 4)
    (x : AddCircle (periodLength n)) : circleVariance n a x ∈ Icc 1 4 := h _

theorem measurable_circleVariance (n : ℕ) {a : ℝ → ℝ≥0} (ha : Measurable a) :
    Measurable (circleVariance n a) :=
  ha.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc _ _).measurable)

theorem periodicVariance_eventually (a : ℝ → ℝ≥0) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, circleVariance n a (x : AddCircle (periodLength n)) = a x := by
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnr : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hx : x ∈ Ioc (-((n:ℝ)+1)) (-((n:ℝ)+1) + periodLength n) := by
    constructor
    · linarith [neg_abs_le x]
    · unfold periodLength
      linarith [le_abs_self x]
  change a ((AddCircle.equivIoc (periodLength n) (-((n : ℝ)+1)) (x : AddCircle _)).val) = _
  rw [AddCircle.equivIoc_coe_eq hx]

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GaussianPass

/-- The only input needed from the circle argument is uniform comparison of its
periodic stationary lifts with Lebesgue measure. The conclusion is the actual
uncut Gaussian kernel on the line with a pointwise stationary density. -/
theorem stationary_density_of_periodic_measures
    (a : ℝ → ℝ≥0) (ha : Measurable a) (har : ∀ x, a x ∈ Icc 1 4)
    (c B : ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hperiod : ∀ n, ∃ μ : Measure ℝ, SFinite μ ∧
      ENNReal.ofReal c • volume ≤ μ ∧ μ ≤ ENNReal.ofReal B • volume ∧
      μ = volume.withDensity (fun y ↦ ∫⁻ x,
        gaussianPDF x (circleVariance n a (x : AddCircle (periodLength n))) y ∂μ)) :
    ∃ ρ : ℝ → ℝ, Measurable ρ ∧ (∀ y, ρ y ∈ Icc (c/3) (3*B)) ∧
      ∀ y, ρ y = ∫ x, ρ x * gaussianPDFReal x (a x) y := by
  let b (n : ℕ) (x : ℝ) := circleVariance n a (x : AddCircle (periodLength n))
  have hm (n : ℕ) : Measurable (b n) :=
    (measurable_circleVariance n ha).comp AddCircle.measurable_mk'
  have hr (n : ℕ) (x : ℝ) : b n x ∈ Icc 1 4 :=
    circleVariance_mem n har _
  have hw (n : ℕ) : ∃ w : ℝ → ℝ, Measurable w ∧ (∀ y, w y ∈ Icc (c/3) (3*B)) ∧
      ∀ y, w y = ∫ x, w x * gaussianPDFReal x (b n x) y := by
    obtain ⟨μ, hμ, hlo, hhi, hs⟩ := hperiod n
    have := hμ
    obtain ⟨w, hwm, hwb, hws, _⟩ := canonical_stationary_density μ (b n) (hm n)
      (hr n) c B hc hB hlo hhi hs
    exact ⟨w, hwm, hwb, hws⟩
  choose w hwm hwb hws using hw
  exact stationary_density_of_approximations a b w (c/3) (3*B)
    (by positivity) ha hm har hr (periodicVariance_eventually a) hwm hwb hws

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace GaussianPass

/-- In one dimension, every measurable Gaussian variance profile in [1,4]
admits a globally two-sided bounded invariant density for its exact transition. -/
theorem bounded_stationary_density (a : ℝ → ℝ≥0) (ha : Measurable a) (har : ∀ x, a x ∈ Icc 1 4) :
    ∃ ρ : ℝ → ℝ, Measurable ρ ∧ (∀ y, ρ y ∈ Icc (1/1152) 36) ∧
      ∀ y, ρ y = ∫ x, ρ x * gaussianPDFReal x (a x) y := by
  have H := stationary_density_of_periodic_measures a ha har (1/384) 12 (by norm_num) (by norm_num)
  norm_num at H
  apply H
  intro n
  let L := periodLength n
  let b := circleVariance n a
  have hb : Measurable b := measurable_circleVariance n ha
  have hbr : ∀ x, b x ∈ Icc 1 4 := circleVariance_mem n har
  obtain ⟨μ, hμ, _, hs, hh, hl⟩ := bounded_wrapped_stationary L b hb hbr
  have hn (x) : b x ≠ 0 := ((hbr x).1.trans_lt' zero_lt_one).ne'
  have hlow : ENNReal.ofReal (1/384:ℝ) • volume ≤ μ := by
    intro s
    change ENNReal.ofReal (1/384:ℝ) * volume s ≤ μ s
    calc
      _ ≤ ENNReal.ofReal (1/384:ℝ) * ((384 : ℝ≥0∞) * μ s) := mul_le_mul_right (hl s) _
      _ = μ s := by
        have hc : ENNReal.ofReal (1/384:ℝ) * (384 : ℝ≥0∞) = 1 := by
          rw [show (384 : ℝ≥0∞) = ENNReal.ofReal (384:ℝ) by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        rw [←mul_assoc, hc, one_mul]
  have ⟨hl', hh'⟩ := repeatMeasure_bounds L μ _ _ hlow hh
  refine ⟨repeatMeasure L (μ.map (circleRep L)), inferInstance, ?_, ?_, periodic_stationary_lift L μ b hb hn hs⟩
  · exact hl'
  · exact hh'

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GaussianPass
open GaussianWalk.Smoothing

theorem split_pair (P R : Kernel ℝ ℝ) [IsMarkovKernel P] [IsMarkovKernel R]
    (μ : Measure ℝ) (hP : P ∘ₘ μ = μ) (hR : R ∘ₘ μ = μ)
    (dual : ∀ (f g : ℝ → ℝ) (A B : ℝ), Measurable f → (∀ x, f x ∈ Icc 0 A) →
      Integrable f μ → Measurable g → (∀ x, g x ∈ Icc 0 B) → Integrable g μ →
      (∫ x, f x * average P g x ∂μ) = ∫ x, average R f x * g x ∂μ)
    (f g : ℝ → ℝ) {A B : ℝ} (hf : Measurable f) (hfb : ∀ x, f x ∈ Icc 0 A) (hfi : Integrable f μ)
    (hg : Measurable g) (hgb : ∀ x, g x ∈ Icc 0 B) (hgi : Integrable g μ) (j k : ℕ) :
    (∫ x, f x * ((average P)^[j+k] g) x ∂μ) =
      ∫ x, ((average R)^[j] f) x * ((average P)^[k] g) x ∂μ := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [show j + 1 + k = j + (k+1) by omega, ih (k+1)]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨hm, hb, hi, _, _⟩ := average_orbit R hR hf hfb hfi j
    obtain ⟨hm', hb', hi', _, _⟩ := average_orbit P hP hg hgb hgi k
    exact dual _ _ A B hm hb hi hm' hb' hi'

/-- Integrating a bounded terminal test after n transitions is the same as
integrating the n-fold backward average against the initial law. -/
theorem backward_integral (P : Kernel ℝ ℝ) [IsMarkovKernel P]
    (μ η : Measure ℝ) [IsFiniteMeasure μ] (hP : P ∘ₘ η = η)
    (g : ℝ → ℝ) {B : ℝ} (hg : Measurable g) (hgb : ∀ x, g x ∈ Icc 0 B)
    (hgi : Integrable g η) (n : ℕ) :
    (∫ x, g x ∂((fun ν : Measure ℝ => P ∘ₘ ν)^[n] μ)) =
      ∫ x, ((average P)^[n] g) x ∂μ := by
  induction n generalizing μ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (P ∘ₘ μ), Function.iterate_succ_apply']
    obtain ⟨hm, hb, _, _, _⟩ := average_orbit P hP hg hgb hgi n
    have hi : Integrable ((average P)^[n] g) (P ∘ₘ μ) :=
      (memLp_of_bounded (ae_of_all _ hb) hm.aestronglyMeasurable 1).integrable le_rfl
    rw [Measure.comp_eq_comp_const_apply] at hi ⊢
    exact Kernel.integral_comp hi

/-- The density appearing in the first transition is taken from the specified point. -/
theorem integrate_seed (η : Measure ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) (g : ℝ → ℝ) :
    (∫ x, g x ∂(η.withDensity (fun x => ENNReal.ofReal (f x)))) = ∫ x, f x*g x ∂η := by
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) g]
  simp only [ENNReal.toReal_ofReal (hfn _), smul_eq_mul]

end GaussianPass

end

noncomputable section

namespace GaussianPass

/-- Telescoping form of the Nash recurrence, valid even when the energy reaches zero. -/
theorem cubic_step {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : v ≤ u - c*u^3) : (1+2*c*u^2)*v^2 ≤ u^2 := by
  by_cases hz : u = 0
  · subst u
    have : v = 0 := by nlinarith
    simp [this]
  have hupos := hu.lt_of_ne (Ne.symm hz)
  let t := c*u^2
  have ht : 0 ≤ t := mul_nonneg hc (sq_nonneg _)
  have h1 : v ≤ u*(1-t) := by dsimp [t]; nlinarith
  have hs : 0 ≤ 1-t := nonneg_of_mul_nonneg_right (hv.trans h1) hupos
  have he : (1+2*t)*(1-t)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 3-2*t by linarith)]
  have hv2 : v^2 ≤ (u*(1-t))^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ u*(1-t)+v by linarith)]
  rw [show 2*c*u^2 = 2*t by dsimp [t]; ring]
  calc
    (1+2*t)*v^2 ≤ (1+2*t)*(u*(1-t))^2 := mul_le_mul_of_nonneg_left hv2 (by linarith)
    _ = u^2*((1+2*t)*(1-t)^2) := by ring
    _ ≤ u^2*1 := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = _ := mul_one _

theorem cubic_decay (u : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (hu : ∀ n, 0 ≤ u n)
    (h : ∀ n, u (n+1) ≤ u n - c*(u n)^3) (n : ℕ) :
    2*c*(n:ℝ)*(u n)^2 ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := cubic_step hc (hu n) (hu (n+1)) (h n)
    by_cases hz : u n = 0
    · have hv : u (n+1)=0 := by
        have hh := h n
        rw [hz] at hh
        simpa using le_antisymm (by simpa using hh) (hu (n+1))
      simp [hv]
    have hp : 0 < (u n)^2 := sq_pos_of_ne_zero hz
    apply le_of_mul_le_mul_right (a := (u n)^2)
    · rw [Nat.cast_succ]
      calc
        2*c*((n:ℝ)+1)*(u (n+1))^2*(u n)^2 =
            (2*c*(n:ℝ)*(u n)^2 + 2*c*(u n)^2)*(u (n+1))^2 := by ring
        _ ≤ (1 + 2*c*(u n)^2)*(u (n+1))^2 :=
            mul_le_mul_of_nonneg_right (add_le_add_left ih _) (sq_nonneg _)
        _ ≤ 1*(u n)^2 := by simpa using hs
    · exact hp

end GaussianPass

end

noncomputable section

open MeasureTheory

namespace GaussianPass

theorem pairing_le_half_energy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    2 * (∫ x, f x * g x ∂μ) ≤ (∫ x, (f x)^2 ∂μ) + ∫ x, (g x)^2 ∂μ := by
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  rw [← integral_const_mul, ← integral_add hf.integrable_sq hg.integrable_sq]
  apply integral_mono (hfg.const_mul _) (hf.integrable_sq.add hg.integrable_sq)
  intro x
  change 2*(f x*g x) ≤ (f x)^2+(g x)^2
  nlinarith [sq_nonneg (f x-g x)]

/-- The same cubic loss for both halves of an n-step transition gives the precise n⁻¹ᐟ²
rate for the pairing. The first unit step is reserved for the initial Dirac mass. -/
theorem paired_decay (u v : ℕ → ℝ) {c p : ℝ} (hc : 0 < c)
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ k, 0 ≤ v k)
    (du : ∀ j, u (j+1) ≤ u j - c*(u j)^3)
    (dv : ∀ k, v (k+1) ≤ v k - c*(v k)^3)
    {n j k : ℕ} (hn : 3 ≤ n) (hj : j = (n-1)/2) (hk : k = n-1-j)
    (hp : 0 ≤ p) (hpair : 2*p ≤ u j + v k) :
    p ≤ Real.sqrt (2/c) / Real.sqrt n := by
  have hjp : 0 < j := by omega
  have hjk : j ≤ k := by omega
  have hnj : n ≤ 4*j := by omega
  have hjr : (0 : ℝ) < j := by exact_mod_cast hjp
  have hjkr : (j:ℝ) ≤ k := by exact_mod_cast hjk
  have hnjr : (n:ℝ) ≤ 4*(j:ℝ) := by exact_mod_cast hnj
  have hud := cubic_decay u hc.le hu du j
  have hvd := cubic_decay v hc.le hv dv k
  have sum₂ : 2*c*j*((u j)^2+(v k)^2) ≤ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 2*c by positivity) (sub_nonneg.mpr hjkr))
      (sq_nonneg (v k))]
  have hsq : 2*p^2 ≤ (u j)^2+(v k)^2 := by
    nlinarith [sq_nonneg (u j-v k),
      mul_nonneg (sub_nonneg.mpr hpair) (show 0 ≤ u j + v k + 2*p by linarith [hu j, hv k])]
  have hup : 2*c*j*p^2 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*c*j by positivity)]
  have hnp : (n:ℝ)*p^2 ≤ 2/c := by
    apply (le_div_iff₀ hc).2
    nlinarith [mul_le_mul_of_nonneg_right hnjr (show 0 ≤ c*p^2 by positivity)]
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀ (Real.sqrt_pos.2 hnr)).2
  apply (Real.le_sqrt (mul_nonneg hp (Real.sqrt_nonneg _)) (by positivity)).2
  nlinarith [Real.sq_sqrt hnr.le, mul_pow p (Real.sqrt n) 2,
    show p^2*(Real.sqrt (n:ℝ))^2 ≤ 2/c by rw [Real.sq_sqrt hnr.le, mul_comm]; exact hnp]

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace GaussianPass

noncomputable def seedDensity (v : ℝ≥0) (ρ : ℝ → ℝ) (y : ℝ) : ℝ :=
  gaussianPDFReal 0 v y / ρ y

noncomputable def intervalTest : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator (fun _ ↦ 1)

theorem gaussianPDFReal_le_one (v : ℝ≥0) (hv : 1 ≤ v) (x y : ℝ) :
    gaussianPDFReal x v y ≤ 1 := by
  have hv' : (1 : ℝ) ≤ v := hv
  have hv0 : 0 < (v : ℝ) := zero_lt_one.trans_le hv'
  have ht : (1:ℝ) ≤ 2*Real.pi*v := by
    have := mul_le_mul_of_nonneg_left hv' (show 0 ≤ 2 * Real.pi by positivity)
    linarith [Real.pi_gt_three]
  have hroot : (1:ℝ) ≤ Real.sqrt (2*Real.pi*v) := by simpa using Real.sqrt_le_sqrt ht
  have hnorm : (Real.sqrt (2*Real.pi*v))⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 hroot
  have hexp : Real.exp (-(y-x)^2/(2*v)) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [gaussianPDFReal]
  simpa only [mul_one] using mul_le_mul hnorm hexp (Real.exp_pos _).le zero_le_one

theorem seed_properties (v : ℝ≥0) (hv : 1 ≤ v) (ρ : ℝ → ℝ) (hρ : Measurable ρ)
    {m : ℝ} (hm : 0 < m) (hl : ∀ y, m ≤ ρ y) :
    let η := (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (ρ x))
    Measurable (seedDensity v ρ) ∧ (∀ y, seedDensity v ρ y ∈ Icc 0 (1/m)) ∧
      Integrable (seedDensity v ρ) η ∧ (∫ y, seedDensity v ρ y ∂η) = 1 ∧
      η.withDensity (fun x ↦ ENNReal.ofReal (seedDensity v ρ x)) = gaussianReal 0 v := by
  dsimp only
  have pos (x : ℝ) := hm.trans_le (hl x)
  have hv0 := (zero_lt_one.trans_le hv).ne'
  have hmeas : Measurable (seedDensity v ρ) := (measurable_gaussianPDFReal 0 v).div hρ
  have hden : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) := hρ.ennreal_ofReal
  have mul_eq (x : ℝ) : ρ x * seedDensity v ρ x = gaussianPDFReal 0 v x := by
    unfold seedDensity
    field_simp [(pos x).ne']
  have hfun : (fun x ↦ (ENNReal.ofReal (ρ x)).toReal • seedDensity v ρ x) = gaussianPDFReal 0 v := by
    funext x
    simpa only [ENNReal.toReal_ofReal (pos x).le, smul_eq_mul] using mul_eq x
  refine ⟨hmeas, fun y ↦ ⟨div_nonneg (gaussianPDFReal_nonneg ..) (pos y).le, ?_⟩, ?_, ?_, ?_⟩
  · exact div_le_div₀ zero_le_one (gaussianPDFReal_le_one v hv 0 y) hm (hl y)
  · rw [integrable_withDensity_iff_integrable_smul' hden (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hfun]
    exact integrable_gaussianPDFReal 0 v
  · rw [integral_withDensity_eq_integral_toReal_smul hden (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      hfun, integral_gaussianPDFReal_eq_one 0 hv0]
  · rw [← withDensity_mul volume hden hmeas.ennreal_ofReal, gaussianReal_of_var_ne_zero 0 hv0]
    congr 1
    funext x
    exact (ENNReal.ofReal_mul (pos x).le).symm.trans (congrArg ENNReal.ofReal (mul_eq x))

theorem integral_intervalTest (ν : Measure ℝ) :
    (∫ x, intervalTest x ∂ν) = ν.real (Icc (-1 : ℝ) 1) := integral_indicator_one measurableSet_Icc

theorem intervalTest_probability (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ENNReal.ofReal (∫ x, intervalTest x ∂ν) = ν (Icc (-1 : ℝ) 1) := by
  rw [integral_intervalTest, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem intervalTest_properties (ρ : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hu : ∀ x, ρ x ≤ M) :
    let η := (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (ρ x))
    Measurable intervalTest ∧ (∀ y, intervalTest y ∈ Icc 0 1) ∧ Integrable intervalTest η ∧
      (∫ y, intervalTest y ∂η) ≤ 2*M := by
  dsimp only
  have hm : (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ≤
      ENNReal.ofReal M • volume := by
    exact (withDensity_mono (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (hu x))).trans_eq
      (withDensity_const _)
  have hv : Integrable intervalTest := by
    rw [intervalTest, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (measure_Icc_lt_top (μ := volume)).ne
  have H : (∫ y, intervalTest y) = 2 := by
    rw [intervalTest, integral_indicator_const 1 measurableSet_Icc]
    norm_num [measureReal_def, Real.volume_Icc]
  have htest (y : ℝ) : intervalTest y ∈ Icc 0 1 := by
    by_cases h : y ∈ Icc (-1 : ℝ) 1 <;> simp [intervalTest, h]
  refine ⟨measurable_const.indicator measurableSet_Icc, htest,
    (hv.smul_measure ENNReal.ofReal_ne_top).mono_measure hm, ?_⟩
  have ht := integral_mono_measure hm (ae_of_all _ fun y ↦ (htest y).1) (hv.smul_measure ENNReal.ofReal_ne_top)
  simpa only [integral_smul_measure, ENNReal.toReal_ofReal hM, smul_eq_mul, H, mul_comm M] using ht

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GaussianPass
open GaussianWalk.Smoothing

/-- Uniform cubic energy loss in both time directions implies the desired probability
bound for the one-step seeded walk. -/
theorem seeded_interval_decay (P R : Kernel ℝ ℝ) [IsMarkovKernel P] [IsMarkovKernel R]
    (η ν : Measure ℝ) [IsProbabilityMeasure ν] (hP : P ∘ₘ η = η) (hR : R ∘ₘ η = η)
    (dual : ∀ (f g : ℝ → ℝ) (A B : ℝ), Measurable f → (∀ x, f x ∈ Icc 0 A) →
      Integrable f η → Measurable g → (∀ x, g x ∈ Icc 0 B) → Integrable g η →
      (∫ x, f x * average P g x ∂η) = ∫ x, average R f x * g x ∂η)
    (f : ℝ → ℝ) {A : ℝ} (hf : Measurable f) (hfb : ∀ x, f x ∈ Icc 0 A) (hfi : Integrable f η)
    (hseed : η.withDensity (fun x => ENNReal.ofReal (f x)) = ν)
    (hg : Measurable intervalTest) (hgb : ∀ x, intervalTest x ∈ Icc 0 1)
    (hgi : Integrable intervalTest η)
    {c : ℝ} (hc : 0 < c)
    (du : ∀ j, let u := fun n => ∫ x, (((average R)^[n] f) x)^2 ∂η
          u (j+1) ≤ u j - c*(u j)^3)
    (dv : ∀ k, let v := fun n => ∫ x, (((average P)^[n] intervalTest) x)^2 ∂η
          v (k+1) ≤ v k - c*(v k)^3)
    (n : ℕ) (hn : 1 ≤ n) :
    ((fun σ : Measure ℝ => P ∘ₘ σ)^[n-1] ν) (Icc (-1 : ℝ) 1) ≤
      ENNReal.ofReal ((2+Real.sqrt (2/c))/Real.sqrt n) := by
  let T := fun σ : Measure ℝ => P ∘ₘ σ
  have hp (k : ℕ) : IsProbabilityMeasure (T^[k] ν) := by
    induction k with
    | zero => exact (inferInstance : IsProbabilityMeasure ν)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      let _ := ih
      change IsProbabilityMeasure (P ∘ₘ T^[k] ν)
      infer_instance
  let νn := T^[n-1] ν
  have : IsProbabilityMeasure νn := hp (n-1)
  change νn _ ≤ _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs := Real.sqrt_pos.2 hn'
  by_cases hlarge : 3 ≤ n
  · let j := (n-1)/2
    let k := n-1-j
    have hjk : j+k = n-1 := by dsimp [j,k]; omega
    let u := fun i : ℕ => ∫ x, (((average R)^[i] f) x)^2 ∂η
    let v := fun i : ℕ => ∫ x, (((average P)^[i] intervalTest) x)^2 ∂η
    let p := ∫ x, intervalTest x ∂νn
    have heq : p = ∫ x, ((average R)^[j] f) x * ((average P)^[k] intervalTest) x ∂η := by
      change (∫ x, intervalTest x ∂(T^[n-1] ν)) = _
      rw [← hjk, backward_integral P ν η hP intervalTest hg hgb hgi,
        ← hseed, integrate_seed η hf (fun x => (hfb x).1)]
      exact split_pair P R η hP hR dual f intervalTest hf hfb hfi hg hgb hgi j k
    have hpair : 2*p ≤ u j + v k := by
      rw [heq]
      exact pairing_le_half_energy η _ _ (average_orbit R hR hf hfb hfi j).2.2.2.2
        (average_orbit P hP hg hgb hgi k).2.2.2.2
    have hdec := paired_decay u v hc (fun i => integral_nonneg (fun _ => sq_nonneg _))
      (fun i => integral_nonneg (fun _ => sq_nonneg _)) du dv hlarge (j:=j) (k:=k) rfl rfl
      (show 0 ≤ p from integral_nonneg (fun x => (hgb x).1)) hpair
    rw [← intervalTest_probability νn]
    exact ENNReal.ofReal_le_ofReal (hdec.trans (div_le_div_of_nonneg_right
      (by linarith) hs.le))
  · have hnr : (n:ℝ) ≤ 4 := by exact_mod_cast (show n ≤ 4 by omega)
    have hroot : Real.sqrt n ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith⟩
    have hc' : (1:ℝ) ≤ (2 + Real.sqrt (2/c))/Real.sqrt n :=
      (le_div_iff₀ hs).2 (by linarith [Real.sqrt_nonneg (2/c)])
    exact (prob_le_one).trans (by simpa using ENNReal.ofReal_le_ofReal hc')

end GaussianPass

end

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal NNReal

namespace GaussianWalk.Smoothing

/-- Stationarity and measure minorization give the physical-space energy inequality
with a Lebesgue dissipation term, uniformly for either time direction. -/
theorem stationary_energy (μ : Measure ℝ) (P Q : Kernel ℝ ℝ)
    [IsMarkovKernel P] [IsMarkovKernel Q]
    {m c B : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c)
    (hρ : ENNReal.ofReal m • volume ≤ μ)
    (hstat : P ∘ₘ μ = μ)
    (hdom : ∀ᵐ x ∂μ, ENNReal.ofReal c • Q x ≤ P x)
    {f : ℝ → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 μ) (hb : ∀ x, ‖f x‖ ≤ B) :
    m * c * (∫ x, variance f (Q x)) ≤
      (∫ x, f x^2 ∂μ) - ∫ x, (∫ y, f y ∂P x)^2 ∂μ := by
  let F := fun x ↦ ∫ y, f y^2 ∂P x
  let G := fun x ↦ (∫ y, f y ∂P x)^2
  let V := fun x ↦ c * variance f (Q x)
  have hi : Integrable (fun y ↦ f y^2) (P ∘ₘ μ) := by rw [hstat]; exact hf₂.integrable_sq
  have hF : Integrable F μ := by
    have H := (Measure.integrable_comp_iff hi.aestronglyMeasurable).1 hi
    simpa only [F, Real.norm_eq_abs, abs_pow, sq_abs] using H.2
  have hint : (∫ x, F x ∂μ) = ∫ y, f y^2 ∂μ := by
    conv_rhs => rw [← hstat, Measure.comp_eq_comp_const_apply]
    rw [Measure.comp_eq_comp_const_apply] at hi
    exact (ProbabilityTheory.Kernel.integral_comp hi).symm
  have mem (ν : Measure ℝ) [IsProbabilityMeasure ν] : MemLp f 2 ν :=
    MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hG : Integrable G μ := by
    apply hF.mono' ((hf.stronglyMeasurable.integral_kernel (κ := P)).pow 2).aestronglyMeasurable
    refine ae_of_all _ fun x ↦ ?_
    change ‖(∫ y, f y ∂P x)^2‖ ≤ ∫ y, f y^2 ∂P x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := variance_nonneg f (P x)
    rw [variance_eq_sub (mem _)] at h
    exact sub_nonneg.mp h
  have hVmeas : Measurable V := by
    have A : V = fun x ↦ c * ((∫ y, f y^2 ∂Q x) - (∫ y, f y ∂Q x)^2) := by
      funext x
      exact congrArg (c * ·) (variance_eq_sub (mem (Q x)))
    rw [A]
    exact measurable_const.mul (((hf.pow_const 2).stronglyMeasurable.integral_kernel (κ := Q)).measurable.sub
      ((hf.stronglyMeasurable.integral_kernel (κ := Q)).measurable.pow_const 2))
  have hV₀ (x : ℝ) : 0 ≤ V x := mul_nonneg hc (variance_nonneg _ _)
  have hstep : ∀ᵐ x ∂μ, V x ≤ F x - G x := by
    filter_upwards [hdom] with x hd
    exact jensen_loss (P x) (Q x) hc hd (mem _) hf.aestronglyMeasurable
  have hV : Integrable V μ := by
    apply hF.mono' hVmeas.aestronglyMeasurable
    filter_upwards [hstep] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hV₀ x)]
    exact hx.trans (sub_le_self _ (sq_nonneg _))
  have hcmp := integral_mono_measure hρ (ae_of_all _ hV₀) hV
  rw [integral_smul_measure, ENNReal.toReal_ofReal hm, smul_eq_mul] at hcmp
  calc
    m * c * (∫ x, variance f (Q x)) = m * ∫ x, V x := by rw [mul_assoc, ← integral_const_mul]
    _ ≤ ∫ x, V x ∂μ := hcmp
    _ ≤ ∫ x, (F x - G x) ∂μ := integral_mono_ae hV (hF.sub hG) hstep
    _ = _ := by rw [integral_sub hF hG, hint]

end GaussianWalk.Smoothing

end

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GaussianWalk.Smoothing

/-- A Gaussian row acting on a measurable function is a translate average. -/
theorem gaussian_average_translate (f : ℝ → ℝ) (hf : Measurable f) (x : ℝ) (v : ℝ≥0) :
    (∫ y, f y ∂gaussianReal x v) = ∫ z, f (x + z) ∂gaussianReal 0 v := by
  have hg : (gaussianReal 0 v).map (x + ·) = gaussianReal x v := by
    simpa using (gaussianReal_map_const_add (μ := (0:ℝ)) (v := v) x)
  rw [← hg, integral_map (by fun_prop) hf.aestronglyMeasurable]

/-- Constant-variance Gaussian averaging preserves Lebesgue measure, in Bochner
form, including the integrability of the output for integrable inputs. -/
theorem gaussian_average_mass (f : ℝ → ℝ) (hf : Measurable f) (hi : Integrable f) (v : ℝ≥0) :
    Integrable (fun x ↦ ∫ y, f y ∂gaussianReal x v) ∧
    (∫ x, ∫ y, f y ∂gaussianReal x v) = ∫ y, f y := by
  let ν := gaussianReal 0 v
  let F := fun z : ℝ × ℝ ↦ f (z.1 + z.2)
  have hF : Measurable F := hf.comp (measurable_fst.add measurable_snd)
  have hFi : Integrable F (volume.prod ν) := by
    apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun y ↦ hi.comp_add_right y
    · change Integrable (fun y ↦ ∫ x : ℝ, ‖f (x+y)‖) ν
      simp_rw [integral_add_right_eq_self (fun x : ℝ ↦ ‖f x‖)]
      exact integrable_const _
  simp_rw [gaussian_average_translate f hf]
  refine ⟨hFi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hFi]
  simp_rw [integral_add_right_eq_self f]
  simp

/-- The integrated variance in the unit-Gaussian reference rows is exactly the
Lebesgue L² loss of ordinary Gaussian convolution. -/
theorem gaussian_integrated_variance (f : ℝ → ℝ) (hf : Measurable f)
    (hf₂ : MemLp f 2 volume) (v : ℝ≥0)
    (hrows : ∀ᵐ x, MemLp f 2 (gaussianReal x v))
    (havg : Integrable (fun x ↦ (∫ y, f y ∂gaussianReal x v)^2)) :
    (∫ x, variance f (gaussianReal x v)) =
      (∫ y, f y^2) - ∫ x, (∫ y, f y ∂gaussianReal x v)^2 := by
  obtain ⟨hi, hm⟩ := gaussian_average_mass (fun y ↦ f y^2) (hf.pow_const 2) hf₂.integrable_sq v
  rw [← hm, ← integral_sub hi havg]
  apply integral_congr_ae
  filter_upwards [hrows] with x h
  exact variance_eq_sub h

/-- For bounded measurable inputs in L²(Lebesgue), all row and convolution
integrability hypotheses of the Gaussian energy identity are automatic. -/
theorem bounded_gaussian_energy (f : ℝ → ℝ) (hf : Measurable f) (hf₂ : MemLp f 2 volume)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (v : ℝ≥0) :
    MemLp (fun x ↦ ∫ y, f y ∂gaussianReal x v) 2 volume ∧
      (∫ x, variance f (gaussianReal x v)) =
        (∫ y, f y^2) - ∫ x, (∫ y, f y ∂gaussianReal x v)^2 := by
  have hm : Measurable (fun x ↦ ∫ y, f y ∂gaussianReal x v) := by
    simp_rw [gaussian_average_translate f hf]
    have H : Measurable (fun z : ℝ × ℝ ↦ f (z.1 + z.2)) := hf.comp (measurable_fst.add measurable_snd)
    exact H.stronglyMeasurable.integral_prod_right'.measurable
  have hr (x : ℝ) : MemLp f 2 (gaussianReal x v) :=
    MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hF := (gaussian_average_mass (fun y ↦ f y^2) (hf.pow_const 2) hf₂.integrable_sq v).1
  have hi : Integrable (fun x ↦ (∫ y, f y ∂gaussianReal x v)^2) := by
    apply hF.mono' (hm.pow_const 2).aestronglyMeasurable
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have H := variance_nonneg f (gaussianReal x v)
    rw [variance_eq_sub (hr x)] at H
    exact sub_nonneg.mp H
  exact ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi,
    gaussian_integrated_variance f hf hf₂ v (ae_of_all _ hr) hi⟩

end GaussianWalk.Smoothing

end

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal NNReal

namespace GaussianWalk.Smoothing

noncomputable def unitRows : Kernel ℝ ℝ := forward (fun _ ↦ 1) measurable_const

instance : IsMarkovKernel unitRows := inferInstanceAs (IsMarkovKernel (forward _ _))

theorem forward_dom (a : ℝ → ℝ≥0) (ha : Measurable a) (hr : ∀ x, a x ∈ Set.Icc 1 4) (x : ℝ) :
    ENNReal.ofReal (1/2 : ℝ) • unitRows x ≤ forward a ha x := by
  change _ ≤ gaussianReal x (a x)
  have hv : a x ≠ 0 := by intro h; have h₁ := (hr x).1; norm_num [h] at h₁
  rw [gaussianReal_of_var_ne_zero x hv]
  apply measure_minorant x _ (by norm_num)
  intro y
  simpa only [one_div, inv_mul_eq_div] using forward_minorant x y (a x) (hr x).1 (hr x).2

theorem backward_dom (ρ : ℝ → ℝ) (hρ : Measurable ρ) (a : ℝ → ℝ≥0) (ha : Measurable a)
    (hr : ∀ x, a x ∈ Set.Icc 1 4) {m M : ℝ} (hm : 0 < m) (hh : ∀ x, ρ x ∈ Set.Icc m M)
    (x : ℝ) :
    ENNReal.ofReal (m/(2*M)) • unitRows x ≤ backward ρ hρ a ha x := by
  have hM := hm.trans_le ((hh x).1.trans (hh x).2)
  apply measure_minorant x _ (by positivity)
  exact fun y ↦ reverse_minorant ρ hm (fun z ↦ (hh z).1) (fun z ↦ (hh z).2) x y
    (a y) (hr y).1 (hr y).2

theorem measureLower (ρ : ℝ → ℝ) {m : ℝ} (h : ∀ x, m ≤ ρ x) :
    ENNReal.ofReal m • volume ≤ volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
  rw [← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (h x))

/-- Transfer Lp and L1 control to Lebesgue measure using the density lower bound. -/
theorem volume_le_inv_smul {μ : Measure ℝ} {m : ℝ} (hm : 0 < m)
    (h : ENNReal.ofReal m • volume ≤ μ) : volume ≤ (ENNReal.ofReal m)⁻¹ • μ := by
  have H : (ENNReal.ofReal m)⁻¹ • (ENNReal.ofReal m • volume) ≤ (ENNReal.ofReal m)⁻¹ • μ := by gcongr
  simpa only [smul_smul, ENNReal.inv_mul_cancel (by simpa using hm : ENNReal.ofReal m ≠ 0)
    ENNReal.ofReal_ne_top, one_smul] using H

/-- Physical energy estimate for each application of either Gaussian transition
operator. All moment and row-integrability hypotheses are discharged. -/
theorem physical_energy {μ : Measure ℝ} (P : Kernel ℝ ℝ) [IsMarkovKernel P] {m c B : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hlo : ENNReal.ofReal m • volume ≤ μ)
    (hstat : P ∘ₘ μ = μ) (hdom : ∀ᵐ x ∂μ, ENNReal.ofReal c • unitRows x ≤ P x)
    {f : ℝ → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 μ) (hb : ∀ x, ‖f x‖ ≤ B) :
    m * c * ((∫ x, f x^2) - ∫ x, (average unitRows f x)^2) ≤
      (∫ x, f x^2 ∂μ) - ∫ x, (average P f x)^2 ∂μ := by
  have hLeb := hf₂.of_measure_le_smul (by simpa using hm : (ENNReal.ofReal m)⁻¹ ≠ ⊤)
    (volume_le_inv_smul hm hlo)
  have H := stationary_energy μ P unitRows hm.le hc hlo hstat hdom hf hf₂ hb
  have q := (bounded_gaussian_energy f hf hLeb hb 1).2
  change (∫ x, variance f (unitRows x)) = _ at q
  rwa [q] at H

/-- The two Gaussian kernels, their common minorizing unit Gaussian, and
every stationarity and duality hypothesis used in the two-sided smoothing proof. -/
theorem walk_environment (a : ℝ → ℝ≥0) (ha : Measurable a) (har : ∀ x, a x ∈ Set.Icc 1 4)
    (ρ : ℝ → ℝ) (hρ : Measurable ρ) {m M : ℝ} (hm : 0 < m)
    (hρb : ∀ x, ρ x ∈ Set.Icc m M)
    (hs : ∀ y, ρ y = ∫ x, ρ x * gaussianPDFReal x (a x) y) :
    let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
    let P := forward a ha
    let R := backward ρ hρ a ha
    let θ := m / (2*M)
    IsMarkovKernel R ∧ (ENNReal.ofReal m • volume ≤ μ) ∧ (μ ≤ ENNReal.ofReal M • volume) ∧
    (P ∘ₘ μ = μ) ∧ (R ∘ₘ μ = μ) ∧
    (∀ x, ENNReal.ofReal θ • unitRows x ≤ P x) ∧ (∀ x, ENNReal.ofReal θ • unitRows x ≤ R x) ∧
    ∀ (f g : ℝ → ℝ) (A B : ℝ), Measurable f → (∀ x, f x ∈ Set.Icc 0 A) →
      Integrable f μ → Measurable g → (∀ x, g x ∈ Set.Icc 0 B) → Integrable g μ →
      (∫ x, f x * average P g x ∂μ) = ∫ x, average R f x * g x ∂μ := by
  dsimp only
  have hp (x) := hm.trans_le (hρb x).1
  have hMm := (hρb 0).1.trans (hρb 0).2
  have hM := hm.trans_le hMm
  have hz (x : ℝ) : a x ≠ 0 := by intro h; have h1 := (har x).1; norm_num [h] at h1
  let hR := backward_markov ρ hρ hp a ha hs
  have H := adjoint_pair ρ hρ hp a ha hz
  have st := stationary_pair _ _ _ H
  refine ⟨hR, measureLower ρ (fun x ↦ (hρb x).1), ?_, st.1, st.2, ?_,
    backward_dom ρ hρ a ha har hm hρb, ?_⟩
  · rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (hρb x).2)
  · intro x
    apply le_trans _ (forward_dom a ha har x)
    have hθ : m/(2*M) ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity : 0<2*M)).mpr
      linarith
    gcongr
  · intro f g A B hf hfb _ hg hgb _
    simpa only [mul_comm (average (backward ρ hρ a ha) f _) (g _)] using
      real_adjoint_pair _ _ H f g hf hg hfb hgb

end GaussianWalk.Smoothing

end

noncomputable section

open MeasureTheory Set Real Filter


namespace GaussianPass.Nash

/-- Uniform lower bound on the Gaussian dissipation multiplier above frequency `r`. -/
theorem gaussianMultiplier_ge {r ξ : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hξ : r ≤ |ξ|) : r ^ 2 / 2 ≤ 1 - Real.exp (-(ξ ^ 2)) := by
  have hsq : r ^ 2 ≤ ξ ^ 2 := by
    calc
      r^2 ≤ |ξ|^2 := by gcongr
      _ = ξ^2 := sq_abs ξ
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1)]
  have hden : (0:ℝ) < 1 + r^2 := by positivity
  have hexp : 1 + r^2 ≤ Real.exp (ξ^2) := by
    linarith [Real.add_one_le_exp (ξ^2)]
  rw [Real.exp_neg]
  have hinv := one_div_le_one_div_of_le hden hexp
  rw [one_div, one_div] at hinv
  have haux : r ^ 2 / 2 ≤ 1 - (1 + r ^ 2)⁻¹ := by
    rw [inv_eq_one_div, le_sub_comm, div_le_iff₀ hden]
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr2)]
  linarith

/-- A one-dimensional frequency split with the Lebesgue measure normalization. -/
theorem gaussianFrequencySplit {h : ℝ → ℝ} {A r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hh : Integrable h) (h0 : ∀ᵐ ξ, 0 ≤ h ξ) (hA : ∀ᵐ ξ, h ξ ≤ A) :
    r ^ 2 / 2 * ((∫ ξ, h ξ) - 2 * r * A) ≤
      ∫ ξ, (1 - Real.exp (-(ξ^2))) * h ξ := by
  let B : Set ℝ := Icc (-r) r
  have hB : MeasurableSet B := measurableSet_Icc
  have hlen : volume.real B = 2*r := by
    simp [B, Real.volume_real_Icc_of_le (by linarith : -r ≤ r)]
    ring
  let m : ℝ → ℝ := fun ξ => 1 - Real.exp (-(ξ ^ 2))
  have hm0 (ξ : ℝ) : 0 ≤ m ξ := by
    simp only [m, sub_nonneg, Real.exp_le_one_iff]
    linarith [sq_nonneg ξ]
  have hm1 (ξ : ℝ) : m ξ ≤ 1 := by dsimp [m]; linarith [Real.exp_pos (-(ξ^2))]
  have hmi : Integrable (fun ξ => m ξ * h ξ) := by
    apply hh.mono' ((by fun_prop : Continuous m).aestronglyMeasurable.mul hh.aestronglyMeasurable)
    filter_upwards [h0] with ξ hpos
    change ‖m ξ * h ξ‖ ≤ h ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hm0 ξ) hpos)]
    exact mul_le_of_le_one_left hpos (hm1 ξ)
  let k : ℝ := r^2/2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hlo : (∫ ξ in B, h ξ) ≤ 2*r*A := by
    have hconst : IntegrableOn (fun _ : ℝ => A) B :=
      integrableOn_const (hs := by simp [B])
    calc
      (∫ ξ in B, h ξ) ≤ ∫ _ : ℝ in B, A :=
        integral_mono_ae hh.integrableOn hconst (ae_restrict_of_ae hA)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, hlen]
  have hhi : k * (∫ ξ in Bᶜ, h ξ) ≤ ∫ ξ in Bᶜ, m ξ * h ξ := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hh.const_mul k).integrableOn hmi.integrableOn
    filter_upwards [ae_restrict_mem hB.compl, ae_restrict_of_ae h0] with ξ hnot hpos
    apply mul_le_mul_of_nonneg_right _ hpos
    exact gaussianMultiplier_ge hr hr1 (by
      by_contra! hsmall
      exact hnot (by simpa [B, abs_lt] using And.intro (abs_lt.mp hsmall).1.le (abs_lt.mp hsmall).2.le))
  have hlo0 : 0 ≤ ∫ ξ in B, m ξ * h ξ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae h0] with ξ hp using mul_nonneg (hm0 ξ) hp
  have hs := integral_add_compl hB hh
  have ht := integral_add_compl hB hmi
  change k * _ ≤ ∫ ξ, m ξ * h ξ
  rw [← hs, ← ht]
  nlinarith [mul_le_mul_of_nonneg_left hlo hk]

/-- A bounded Fourier density has cubic dissipation after one-step smoothing. -/
theorem gaussianCubicDissipation {h : ℝ → ℝ} {A : ℝ} (hApos : 0 < A)
    (hh : Integrable h) (h0 : ∀ᵐ ξ, 0 ≤ h ξ) (hA : ∀ᵐ ξ, h ξ ≤ A)
    (hsmooth : (∫ ξ, h ξ) ≤ 4 * A) :
    (∫ ξ, h ξ) ^ 3 ≤ 64 * A^2 * ∫ ξ, (1 - Real.exp (-(ξ^2))) * h ξ := by
  let u := ∫ ξ, h ξ
  have hu : 0 ≤ u := integral_nonneg_of_ae h0
  have hden : 0 < 4*A := by positivity
  have hr : 0 ≤ u / (4*A) := div_nonneg hu hden.le
  have hr1 : u / (4*A) ≤ 1 := (div_le_one hden).2 hsmooth
  have H := gaussianFrequencySplit hr hr1 hh h0 hA
  change (u / (4 * A))^2 / 2 * (u - 2 * (u / (4 * A)) * A) ≤ _ at H
  field_simp [ne_of_gt hApos] at H
  change u^3 ≤ _
  nlinarith

end GaussianPass.Nash

end

noncomputable section

open MeasureTheory Set Filter
open scoped FourierTransform
namespace GaussianPass.Nash

open scoped SchwartzMap ContDiff
open FourierTransform

/-- On an integrable `L²` function the Plancherel representative agrees a.e. with the integral transform. -/
theorem fourierL2_eq_integral_ae (f : Lp ℂ 2 (volume : Measure ℝ)) (hf : Integrable (fun x => f x)) :
    (fun x => (𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) x) =ᵐ[volume] 𝓕 (fun x => f x) := by
  have h1 := memLp_one_iff_integrable.mpr hf
  have hc : Continuous (𝓕 (fun x => f x)) := by
    rw [← Real.fourierTransform_toLp h1]
    exact (Real.Lp.fourierTransform h1.toLp).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp (𝓕 f)).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hgc
  have hC : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hD : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let s : 𝓢(ℝ, ℂ) := hC.toSchwartzMap hD
  have hdist := congrArg (fun T : 𝓢'(ℝ, ℂ) => T s) (Lp.fourier_toTemperedDistribution_eq f)
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (μ := volume) (ν := volume) (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner s.integrable hf
  have hF : (∫ x, (𝓕 s : 𝓢(ℝ, ℂ)) x • f x) = ∫ x, s x • (𝓕 (fun x => f x)) x := by
    simpa [SchwartzMap.fourier_coe, Real.fourier_eq, VectorFourier.fourierIntegral] using hflip
  change Lp.toTemperedDistribution f (𝓕 s) = Lp.toTemperedDistribution (𝓕 f) s at hdist
  simp only [Lp.toTemperedDistribution_apply] at hdist
  simpa [s] using hdist.symm.trans hF

/-- The spectral integral is the squared `L²` norm in physical space. -/
theorem integral_fourier_norm_sq (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ ξ, ‖(𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2) = ‖f‖ ^ 2 := by
  let F := (𝓕 f : Lp ℂ 2 (volume : Measure ℝ))
  apply Complex.ofRealLI.injective
  calc
    _ = ∫ ξ : ℝ, Complex.ofRealLI (‖F ξ‖^2) := (Complex.ofRealLI.integral_comp_comm _).symm
    _ = inner ℂ F F := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards with ξ
      simp [Complex.ofRealLI_apply, Complex.ofReal_pow]
    _ = inner ℂ f f := Lp.inner_fourier_eq f f
    _ = _ := by
      simp [Complex.ofRealLI_apply, Complex.ofReal_pow]

end GaussianPass.Nash

end

noncomputable section

open FourierTransform MeasureTheory Filter
open scoped FourierTransform
namespace GaussianPass.Nash

/-- The Gaussian Nash estimate for arbitrary integrable `L²` data with a one-step smoothing bound. -/
theorem gaussianNashLp (f : Lp ℂ 2 (volume : Measure ℝ)) {M : ℝ} (hM : 0 < M)
    (hf : Integrable (fun x => f x)) (hL1 : ∫ x, ‖f x‖ ≤ M)
    (hsmooth : ‖f‖ ^ 2 ≤ 4 * M ^ 2) :
    ‖f‖ ^ 6 ≤ 64 * M^4 * ∫ ξ, (1 - Real.exp (-(ξ^2))) * ‖(𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2 := by
  have hb : ∀ᵐ ξ, ‖(𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2 ≤ M^2 := by
    filter_upwards [fourierL2_eq_integral_ae f hf] with ξ hξ
    rw [hξ]
    have hh : ‖𝓕 (fun x => f x) ξ‖ ≤ ∫ x, ‖f x‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm _ _ (innerₗ ℝ) _ ξ
    exact pow_le_pow_left₀ (norm_nonneg _) (hh.trans hL1) 2
  have H := gaussianCubicDissipation (A := M^2) (sq_pos_of_pos hM)
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (𝓕 f))).mp (Lp.memLp (𝓕 f))))
    (ae_of_all _ fun x => sq_nonneg _) hb (by rw [integral_fourier_norm_sq]; exact hsmooth)
  rw [integral_fourier_norm_sq] at H
  convert H using 1 <;> ring

/-- Quantitative one-step energy loss for any smoother with at least Gaussian Fourier damping. -/
theorem gaussianNashEnergy (f g : Lp ℂ 2 (volume : Measure ℝ)) {M : ℝ} (hM : 0 < M)
    (hf : Integrable (fun x => f x)) (hL1 : ∫ x, ‖f x‖ ≤ M)
    (hsmooth : ‖f‖ ^ 2 ≤ 4 * M ^ 2)
    (hfg : ∀ᵐ ξ, ‖(𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2 ≤
        Real.exp (-(ξ^2)) * ‖(𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2) :
    ‖f‖ ^ 6 ≤ 64 * M^4 * (‖f‖^2 - ‖g‖^2) := by
  let F := (𝓕 f : Lp ℂ 2 (volume : Measure ℝ))
  let G := (𝓕 g : Lp ℂ 2 (volume : Measure ℝ))
  have hFi : Integrable (fun x => ‖F x‖^2) := (Lp.memLp F).integrable_norm_pow (by norm_num)
  have hGi : Integrable (fun x => ‖G x‖^2) := (Lp.memLp G).integrable_norm_pow (by norm_num)
  have heI : Integrable (fun ξ => (1 - Real.exp (-(ξ^2))) * ‖F ξ‖^2) := by
    apply hFi.mono'
    · exact (by fun_prop : Continuous (fun ξ : ℝ => 1 - Real.exp (-(ξ^2)))).aestronglyMeasurable.mul
        hFi.aestronglyMeasurable
    filter_upwards with ξ
    have hpos : 0 ≤ 1 - Real.exp (-(ξ^2)) := by
      rw [sub_nonneg, Real.exp_le_one_iff]
      linarith [sq_nonneg ξ]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpos (sq_nonneg _))]
    apply mul_le_of_le_one_left (sq_nonneg _)
    linarith [Real.exp_pos (-(ξ^2))]
  apply (gaussianNashLp f hM hf hL1 hsmooth).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_fourier_norm_sq f, ← integral_fourier_norm_sq g, ← integral_sub hFi hGi]
  apply integral_mono_ae heI (hFi.sub hGi)
  filter_upwards [hfg] with ξ h
  change _ ≤ ‖F ξ‖^2 - ‖G ξ‖^2
  change ‖G ξ‖^2 ≤ _ * ‖F ξ‖^2 at h
  nlinarith


end GaussianPass.Nash

end

noncomputable section

open FourierTransform MeasureTheory Filter
open scoped FourierTransform
namespace GaussianPass.Nash

theorem integral_norm_sq_lp (F : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ x, ‖F x‖^2) = ‖F‖^2 := by
  let G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ F
  have hG : 𝓕 G = F := fourier_fourierInv_eq F
  calc
    _ = ∫ x, ‖(𝓕 G : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^2 := by rw [hG]
    _ = ‖G‖^2 := integral_fourier_norm_sq G
    _ = _ := by rw [← Lp.norm_fourier_eq G, hG]

/-- Real data version, expressed solely in physical-space integrals with the classical
integral Fourier transform used to verify damping of the convolution. -/
theorem gaussianNashReal (f g : ℝ → ℝ) {M : ℝ} (hM : 0 < M)
    (hf1 : Integrable f) (hg1 : Integrable g) (hf2 : MemLp f 2) (hg2 : MemLp g 2)
    (hL1 : ∫ x, |f x| ≤ M) (hsmooth : (∫ x, f x^2) ≤ 4*M^2)
    (hFourier : ∀ ξ : ℝ, ‖𝓕 (fun x => (g x : ℂ)) ξ‖^2 ≤
      Real.exp (-(ξ^2)) * ‖𝓕 (fun x => (f x : ℂ)) ξ‖^2) :
    (∫ x, f x^2)^3 ≤ 64*M^4 * ((∫ x, f x^2) - ∫ x, g x^2) := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := (hf2.ofReal (K := ℂ)).toLp _
  let G : Lp ℂ 2 (volume : Measure ℝ) := (hg2.ofReal (K := ℂ)).toLp _
  have hF : (fun x => F x) =ᵐ[volume] (fun x => (f x : ℂ)) := (hf2.ofReal (K := ℂ)).coeFn_toLp
  have hG : (fun x => G x) =ᵐ[volume] (fun x => (g x : ℂ)) := (hg2.ofReal (K := ℂ)).coeFn_toLp
  have hFi := (Complex.ofRealCLM.integrable_comp hf1).congr hF.symm
  have hGi := (Complex.ofRealCLM.integrable_comp hg1).congr hG.symm
  have heq {h : ℝ → ℝ} {H : Lp ℂ 2 (volume : Measure ℝ)}
      (hH : (fun x => H x) =ᵐ[volume] (fun x => (h x : ℂ))) :
      ‖H‖^2 = ∫ x, h x^2 := by
    rw [← integral_norm_sq_lp H]
    apply integral_congr_ae
    filter_upwards [hH] with x hx
    simp [hx, Real.norm_eq_abs]
  have H := gaussianNashEnergy F G hM hFi (by
      have : (∫ x, ‖F x‖) = ∫ x, |f x| := by
        apply integral_congr_ae
        filter_upwards [hF] with x hx
        simp [hx, Real.norm_eq_abs]
      simpa [this] using hL1)
    (by rw [heq hF]; exact hsmooth) (by
      filter_upwards [fourierL2_eq_integral_ae F hFi, fourierL2_eq_integral_ae G hGi] with ξ hfle hgle
      rw [hfle,hgle,Real.fourier_congr_ae hG, Real.fourier_congr_ae hF]
      exact hFourier ξ)
  rw [show ‖F‖^6 = (‖F‖^2)^3 by ring, heq hF, heq hG] at H
  exact H

/-- Transfer of the physical Nash estimate to a weighted energy after a minorized
Jensen step. Constants remain uniform upon iteration. -/
theorem weighted_nash_step {U V E E' L B m c : ℝ} (_hU : 0 ≤ U) (hE : 0 ≤ E)
    (hL : 0 < L) (hB : 0 < B) (hm : 0 < m) (hc : 0 < c)
    (hnash : U^3 ≤ 64 * L^4 * (U - V)) (hcompare : E ≤ B*U)
    (hjensen : m*c*(U-V) ≤ E - E') :
    E' ≤ E - (m*c/(64*L^4*B^3))*E^3 := by
  have hid : E^3 ≤ B^3*U^3 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hE hcompare 3
  have h1 := mul_le_mul_of_nonneg_left hnash (by positivity : 0 ≤ B^3)
  have h2 := mul_le_mul_of_nonneg_left (hid.trans h1) (by positivity : 0 ≤ m*c)
  have h3 := mul_le_mul_of_nonneg_left hjensen (by positivity : 0 ≤ 64*L^4*B^3)
  have hden : 0 < 64*L^4*B^3 := by positivity
  rw [le_sub_comm, div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith

end GaussianPass.Nash

end

noncomputable section

open MeasureTheory ProbabilityTheory FourierTransform
open scoped FourierTransform Convolution

namespace GaussianPass.Nash

noncomputable def standardGaussian (x : ℝ) : ℂ := gaussianPDFReal 0 1 x

theorem integrable_standardGaussian : Integrable standardGaussian :=
  Complex.ofRealCLM.integrable_comp (integrable_gaussianPDFReal 0 1)

theorem fourier_standardGaussian (ξ : ℝ) :
    𝓕 standardGaussian ξ = (Real.exp (-(2 * Real.pi^2 * ξ^2)) : ℝ) := by
  have he := charFun_gaussianReal (μ := 0) (v := 1) (-(2 * Real.pi * ξ))
  rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul one_ne_zero] at he
  calc
    𝓕 standardGaussian ξ = ∫ x : ℝ, gaussianPDFReal 0 1 x •
        Complex.exp ((↑x : ℂ) * (↑(-(2 * Real.pi * ξ)) : ℂ) * Complex.I) := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      congr 1
      funext x
      rw [Complex.real_smul, smul_eq_mul, mul_comm]
      congr 2
      push_cast
      ring
    _ = _ := by
      convert he using 1
      · congr 1
        funext x
        congr 2
        ring
      · rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring

theorem fourier_gaussian_convolution (f : ℝ → ℂ) (hf : Integrable f) (ξ : ℝ) :
    𝓕 (standardGaussian ⋆[ContinuousLinearMap.mul ℂ ℂ] f) ξ =
      (Real.exp (-(2 * Real.pi^2 * ξ^2)) : ℝ) * 𝓕 f ξ := by
  rw [Real.fourier_mul_convolution_eq integrable_standardGaussian hf, fourier_standardGaussian]

/-- The actual unit-variance Gaussian Markov row is convolution with the centered
unit Gaussian, including its complexification. -/
theorem gaussian_row_eq_convolution (f : ℝ → ℝ) (x : ℝ) :
    (↑(∫ y, f y ∂gaussianReal x 1) : ℂ) =
      ((fun y => (f y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] standardGaussian) x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_complex_ofReal]
  unfold MeasureTheory.convolution
  apply integral_congr_ae
  filter_upwards with y
  have hq : gaussianPDFReal x 1 y = gaussianPDFReal 0 1 (x-y) := by
    have heq : (y-x)^2 = (x-y)^2 := by ring
    simp only [gaussianPDFReal, sub_zero, heq]
  change (↑(gaussianPDFReal x 1 y • f y) : ℂ) = (f y : ℂ) * ↑(gaussianPDFReal 0 1 (x-y))
  rw [hq, smul_eq_mul, Complex.ofReal_mul, mul_comm]

/-- Pointwise Fourier multiplier for the actual real Gaussian transition row. -/
theorem fourier_gaussian_row (f : ℝ → ℝ) (hf : Integrable f) (ξ : ℝ) :
    𝓕 (fun x => (↑(∫ y, f y ∂gaussianReal x 1) : ℂ)) ξ =
      (↑(Real.exp (-(2 * Real.pi^2 * ξ^2))) : ℂ) * 𝓕 (fun x => (f x : ℂ)) ξ := by
  simp_rw [gaussian_row_eq_convolution f]
  let fC : ℝ → ℂ := fun x => (f x : ℂ)
  have hC : Integrable fC := Complex.ofRealCLM.integrable_comp hf
  change 𝓕 (fC ⋆[ContinuousLinearMap.mul ℂ ℂ] standardGaussian) ξ = _ * 𝓕 fC ξ
  rw [Real.fourier_mul_convolution_eq hC integrable_standardGaussian,
    fourier_standardGaussian, mul_comm]

/-- The squared multiplier for variance one is at most exp(-ξ²) in the
mathlib Fourier convention, which suffices for the frequency split. -/
theorem gaussian_row_frequency_bound (f : ℝ → ℝ) (hf : Integrable f) (ξ : ℝ) :
    ‖𝓕 (fun x => (↑(∫ y, f y ∂gaussianReal x 1) : ℂ)) ξ‖^2 ≤
      Real.exp (-(ξ^2)) * ‖𝓕 (fun x => (f x : ℂ)) ξ‖^2 := by
  rw [fourier_gaussian_row f hf, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, pow_two (Real.exp _), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  have hp : 1 ≤ 4 * Real.pi^2 := by nlinarith [Real.two_le_pi, sq_nonneg (Real.pi-2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg ξ)]

end GaussianPass.Nash

end

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianWalk.Smoothing
open scoped MeasureTheory ENNReal NNReal

namespace GaussianPass.Nash

/-- Stationarity, Gaussian row minorization and Lebesgue norm comparisons put
the energy of the actual Markov iterate under a concrete cubic drift. -/
theorem stationary_nash_step (η : Measure ℝ) (P : Kernel ℝ ℝ) [IsMarkovKernel P]
    {m M c₀ B L : ℝ} (hm : 0 < m) (hM : 0 < M) (hc : 0 < c₀) (hL : 0 < L)
    (hlo : ENNReal.ofReal m • volume ≤ η) (hstat : P ∘ₘ η = η)
    (hdom : ∀ᵐ x ∂η, ENNReal.ofReal c₀ • gaussianReal x 1 ≤ P x)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ B)
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) (hfη : MemLp f 2 η)
    (habs : ∫ x, |f x| ≤ L) (hsm : (∫ x, f x^2) ≤ 4*L^2)
    (hcomp : (∫ x, f x^2 ∂η) ≤ M*(∫ x, f x^2)) :
    (∫ x, (average P f x)^2 ∂η) ≤ (∫ x, f x^2 ∂η) -
      (m*c₀/(64*L^4*M^3))*(∫ x, f x^2 ∂η)^3 := by
  have hq2 := (bounded_gaussian_energy f hf hf2 hb 1).1
  have hq1 := (gaussian_average_mass f hf hf1 1).1
  have H := gaussianNashReal f _ hL hf1 hq1 hf2 hq2 habs hsm (gaussian_row_frequency_bound f hf1)
  have J := physical_energy P hm hc.le hlo hstat hdom hf hfη hb
  exact weighted_nash_step (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) hL hM hm hc H hcomp J

end GaussianPass.Nash

end

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GaussianPass.Nash

theorem transfer_orbit_moments (μ : Measure ℝ) {m M B D : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hb : 0 ≤ B)
    (hlo : ENNReal.ofReal m • volume ≤ μ) (hhi : μ ≤ ENNReal.ofReal M • volume)
    {f : ℝ → ℝ} (hf : Measurable f) (hr : ∀ x, f x ∈ Icc 0 B)
    (hi : Integrable f μ) (hD : ∫ x, f x ∂μ ≤ D) :
    Integrable f ∧ MemLp f 2 ∧ (∫ x, f x) ≤ D/m ∧ (∫ x, f x^2) ≤ B*(D/m) ∧
      (∫ x, f x^2 ∂μ) ≤ M * (∫ x, f x^2) := by
  have h0 := fun x ↦ (hr x).1
  have hiV : Integrable f :=
    (integrable_smul_measure (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).1 (hi.mono_measure hlo)
  have hsq (x : ℝ) : f x ^ 2 ≤ B * f x := by
    simpa only [sq] using mul_le_mul_of_nonneg_right (hr x).2 (h0 x)
  have hiSq : Integrable (fun x ↦ f x^2) := by
    apply (hiV.const_mul B).mono' (hf.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x))] using hsq x
  have hmass : (∫ x, f x) ≤ D/m := by
    apply (le_div_iff₀ hm).2
    have H := integral_mono_measure hlo (ae_of_all _ h0) hi
    simpa only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hm.le, mul_comm m] using H.trans hD
  refine ⟨hiV, (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hiSq, hmass, ?_, ?_⟩
  · have H := integral_mono hiSq (hiV.const_mul B) hsq
    rw [integral_const_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_left hmass hb)
  · have H := integral_mono_measure hhi (ae_of_all _ fun x ↦ sq_nonneg (f x))
      (hiSq.smul_measure ENNReal.ofReal_ne_top)
    simpa only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hM] using H

end GaussianPass.Nash

end

noncomputable section

open MeasureTheory ProbabilityTheory GaussianWalk.Smoothing
open scoped MeasureTheory ENNReal

namespace GaussianPass.Nash

/-- A common Nash coefficient for all nonnegative seeds with a given sup and mass bound. -/
noncomputable def nashCoefficient (m M c₀ B D : ℝ) :=
  m*c₀ / (64*(1+B+D/m)^4*M^3)

theorem nashCoefficient_pos {m M c₀ B D : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hc : 0 < c₀) (hB : 0 ≤ B) (hD : 0 ≤ D) : 0 < nashCoefficient m M c₀ B D := by
  unfold nashCoefficient
  positivity

/-- Cubic drift for the actual powers of any stationary Markov operator whose rows
minorize standard Gaussian rows, uniformly in the nonnegative seed. -/
theorem orbit_nash_recurrence (η : Measure ℝ) (P : Kernel ℝ ℝ) [IsMarkovKernel P]
    {m M c₀ B D : ℝ} (hm : 0 < m) (hM : 0 < M) (hc : 0 < c₀) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hlo : ENNReal.ofReal m • volume ≤ η) (hhi : η ≤ ENNReal.ofReal M • volume)
    (hstat : P ∘ₘ η = η)
    (hdom : ∀ᵐ x ∂η, ENNReal.ofReal c₀ • gaussianReal x 1 ≤ P x)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc 0 B)
    (hi : Integrable f η) (hmass : ∫ x, f x ∂η ≤ D) (n : ℕ) :
    (∫ x, (((average P)^[n+1]) f x)^2 ∂η) ≤ (∫ x, (((average P)^[n]) f x)^2 ∂η) -
       nashCoefficient m M c₀ B D * (∫ x, (((average P)^[n]) f x)^2 ∂η)^3 := by
  let g := ((average P)^[n]) f
  obtain ⟨hgm,hgr,hgi,hgM,hg2⟩ := average_orbit P hstat hf hb hi n
  obtain ⟨hgi',hg2',hg1,hgs,hgc⟩ :=
    transfer_orbit_moments η hm hM.le hB hlo hhi hgm hgr hgi (hgM.le.trans hmass)
  have hdm : 0 ≤ D/m := div_nonneg hD hm.le
  let L := 1+B+D/m
  have hL : 0 < L := by dsimp [L]; positivity
  have hnorm : ∀ x, ‖g x‖ ≤ B := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hgr x).1]
    exact (hgr x).2
  have habs : ∫ x, |g x| ≤ L := by
    have he : (fun x => |g x|) = g := funext fun x => abs_of_nonneg (hgr x).1
    rw [he]
    exact hg1.trans (by dsimp [L]; linarith)
  have hsm : (∫ x, g x^2) ≤ 4*L^2 := by
    have hB' : B ≤ L := by dsimp [L]; linarith
    have hD' : D/m ≤ L := by dsimp [L]; linarith
    have hx := mul_le_mul hB' hD' hdm hL.le
    nlinarith [sq_nonneg L]
  rw [Function.iterate_succ_apply']
  exact stationary_nash_step η P hm hM hc hL hlo hstat hdom hgm hnorm hgi' hg2' hg2 habs hsm hgc

theorem orbit_nash_decay (η : Measure ℝ) (P : Kernel ℝ ℝ) [IsMarkovKernel P]
    {m M c₀ B D : ℝ} (hm : 0 < m) (hM : 0 < M) (hc : 0 < c₀) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hlo : ENNReal.ofReal m • volume ≤ η) (hhi : η ≤ ENNReal.ofReal M • volume)
    (hstat : P ∘ₘ η = η)
    (hdom : ∀ᵐ x ∂η, ENNReal.ofReal c₀ • gaussianReal x 1 ≤ P x)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc 0 B)
    (hi : Integrable f η) (hmass : ∫ x, f x ∂η ≤ D) (n : ℕ) :
    2*nashCoefficient m M c₀ B D*(n:ℝ) * (∫ x, (((average P)^[n]) f x)^2 ∂η)^2 ≤ 1 :=
  GaussianPass.cubic_decay (fun k => ∫ x, (((average P)^[k]) f x)^2 ∂η)
    (nashCoefficient_pos hm hM hc hB hD).le
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (orbit_nash_recurrence η P hm hM hc hB hD hlo hhi hstat hdom hf hb hi hmass) n

end GaussianPass.Nash

end

noncomputable section

open MeasureTheory ProbabilityTheory Set
open GaussianPass GaussianPass.Nash GaussianWalk.Smoothing
open scoped ENNReal NNReal

/-- A Borel choice of a Gaussian step size in [1,2] satisfies the uniform
one-dimensional interval anticoncentration bound from every positive time at the origin. -/
theorem GaussianPass.uniform_seeded_walk : ∃ C : ℝ, ∀ (σ : ℝ → ℝ) (hσ : Measurable σ),
      (∀ x, σ x ∈ Icc (1:ℝ) 2) → ∀ n : ℕ, 1 ≤ n →
        ((fun ν : Measure ℝ ↦ GaussianWalk.Smoothing.forward (variance ∘ σ)
          (measurable_variance.comp hσ) ∘ₘ ν)^[n-1] (gaussianReal 0 (variance (σ 0))))
          (Icc (-1:ℝ) 1) ≤ ENNReal.ofReal (C / Real.sqrt n) := by
  let m : ℝ := 1/1152
  let M : ℝ := 36
  let θ := m/(2*M)
  let B := 1/m
  let D := 2*M
  let c := nashCoefficient m M θ B D
  have hm : 0 < m := by norm_num [m]
  have hM : 0 < M := by norm_num [M]
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hB : 1 ≤ B := by norm_num [B,m]
  have hD : 1 ≤ D := by norm_num [D,M]
  have hc : 0 < c := nashCoefficient_pos hm hM hθ (zero_le_one.trans hB) (zero_le_one.trans hD)
  refine ⟨2+Real.sqrt (2/c), ?_⟩
  intro σ hσ hr n hn
  let a := variance ∘ σ
  obtain ⟨ha,har,_⟩ := variance_properties hσ hr
  obtain ⟨ρ,hρ,hρb,hs⟩ := bounded_stationary_density a ha har
  let η := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (ρ x))
  let P := forward a ha
  let R := backward ρ hρ a ha
  obtain ⟨hRm,hlo,hhi,hP,hR,hPd,hRd,hdual⟩ :=
    walk_environment a ha har ρ hρ hm hρb hs
  have : IsMarkovKernel R := hRm
  obtain ⟨hf,hfb,hfi,hfm,hseed⟩ :=
    seed_properties (a 0) (har 0).1 ρ hρ hm (fun x => (hρb x).1)
  obtain ⟨hg,hgb,hgi,hgm⟩ := intervalTest_properties ρ hM.le (fun x => (hρb x).2)
  let f := seedDensity (a 0) ρ
  have hfu := orbit_nash_recurrence η R hm hM hθ (zero_le_one.trans hB) (zero_le_one.trans hD)
    hlo hhi hR (ae_of_all η hRd) hf hfb hfi (hfm.le.trans hD)
  have hgb' (x : ℝ) : intervalTest x ∈ Icc 0 B := ⟨(hgb x).1,(hgb x).2.trans hB⟩
  have hgu := orbit_nash_recurrence η P hm hM hθ (zero_le_one.trans hB) (zero_le_one.trans hD)
    hlo hhi hP (ae_of_all η hPd) hg hgb' hgi hgm
  exact seeded_interval_decay P R η (gaussianReal 0 (a 0)) hP hR hdual f hf hfb hfi hseed
    hg hgb hgi hc hfu hgu n hn

end

noncomputable section

/-- Uniform one-dimensional anticoncentration for the Gaussian walk from the origin. -/
theorem OMA.solution : type_of% @OMA.S_mo_476168.main :=
  GaussianPass.target_of_seeded_bound GaussianPass.uniform_seeded_walk

end

