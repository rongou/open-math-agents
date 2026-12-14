import OMAStatements.S_mo_474293
import Mathlib

-- Problem: mo-474293
-- Upstream: https://mathoverflow.net/questions/474293
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux474293

open MeasureTheory Real FourierTransform

noncomputable def g (d : ℕ) (s : ℝ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  fun y => ((Real.exp (-‖y‖ ^ 2 + s * ‖y‖) : ℝ) : ℂ)

theorem g_cont (d : ℕ) (s : ℝ) : Continuous (g d s) := by
  unfold g
  fun_prop

theorem g_int (d : ℕ) (s : ℝ) : Integrable (g d s) := by
  have h0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d))
    (b := (1 / 2 : ℂ)) (by norm_num) 0 0
  have h1 := (h0.norm.const_mul (Real.exp (s ^ 2 / 2)))
  refine h1.mono' (g_cont d s).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have e1 : ‖g d s y‖ = Real.exp (-‖y‖ ^ 2 + s * ‖y‖) := by
    unfold g
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have e2 : ‖Complex.exp (-(1 / 2 : ℂ) * (‖y‖ : ℂ) ^ 2 + 0 * ((inner ℝ (0 : EuclideanSpace ℝ (Fin d)) y : ℝ) : ℂ))‖
      = Real.exp (-(1 / 2) * ‖y‖ ^ 2) := by
    rw [Complex.norm_exp]
    congr 1
    have : (-(1 / 2 : ℂ) * (‖y‖ : ℂ) ^ 2 + 0 * ((inner ℝ (0 : EuclideanSpace ℝ (Fin d)) y : ℝ) : ℂ))
        = ((-(1 / 2) * ‖y‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [e1]
  refine le_trans ?_ (le_of_eq (congrArg (fun t => Real.exp (s ^ 2 / 2) * t) e2.symm))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith [sq_nonneg (‖y‖ - s)]

theorem inv_eq_fourier (d : ℕ) (s : ℝ) : 𝓕⁻ (g d s) = 𝓕 (g d s) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  congr 1
  funext y
  simp [g]

theorem inner_eq (d : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ y : EuclideanSpace ℝ (Fin d),
        Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x y : ℝ) : ℂ)) *
          ((Real.exp (-‖y‖ ^ 2 + s * ‖y‖) : ℝ) : ℂ)) = 𝓕 (g d s) x := by
  rw [← inv_eq_fourier, Real.fourierInv_eq']
  congr 1
  funext y
  rw [smul_eq_mul, real_inner_comm]
  unfold g
  congr 2
  push_cast
  ring

theorem key (d : ℕ) (hd : 0 < d) (s : ℝ) (hs : 0 ≤ s) :
    ENNReal.ofReal (Real.exp (s ^ 2 / 4)) ≤ ∫⁻ x, ‖𝓕 (g d s) x‖ₑ := by
  have hcont : Continuous (𝓕 (g d s)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) (g_int d s)
  by_cases hI : Integrable (𝓕 (g d s))
  · let y0 : EuclideanSpace ℝ (Fin d) := (s / 2) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have hy0 : ‖y0‖ = s / 2 := by
      simp only [y0, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      exact abs_of_nonneg (by positivity)
    have h1 : 𝓕⁻ (𝓕 (g d s)) y0 = g d s y0 :=
      (g_int d s).fourierInv_fourier_eq hI (g_cont d s).continuousAt
    have h2 : ‖𝓕⁻ (𝓕 (g d s)) y0‖ ≤ ∫ x, ‖𝓕 (g d s) x‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    have h3 : ‖g d s y0‖ = Real.exp (s ^ 2 / 4) := by
      unfold g
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hy0]
      congr 1
      ring
    rw [← ofReal_integral_norm_eq_lintegral_enorm hI, ← h3, ← h1]
    exact ENNReal.ofReal_le_ofReal h2
  · have : ¬ HasFiniteIntegral (𝓕 (g d s)) := fun h => hI ⟨hcont.aestronglyMeasurable, h⟩
    rw [hasFiniteIntegral_iff_enorm, not_lt, top_le_iff] at this
    rw [this]
    exact le_top

end OMA.Aux474293

open OMA.Aux474293 in
theorem OMA.solution : type_of% @OMA.S_mo_474293.main := by
  intro d hd
  have main1 : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal (Real.exp (r / 4)) ≤ OMA.S_mo_474293.cConst d r := by
    intro r hr
    have h := key d hd (Real.sqrt r) (Real.sqrt_nonneg r)
    rw [Real.sq_sqrt hr] at h
    unfold OMA.S_mo_474293.cConst
    simp_rw [inner_eq]
    exact h
  refine ⟨main1, ?_⟩
  rintro ⟨C, hC⟩
  have h1 := (main1 (4 * C) (by positivity)).trans (hC (4 * C) (by positivity))
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff C.coe_nonneg] at h1
  have h2 := Real.add_one_le_exp (C : ℝ)
  rw [show (4 * (C : ℝ)) / 4 = C by ring] at h1
  linarith
