import Mathlib

/-!
# Nonlinear Markov process: exact stationary Gaussian-CDF moment

Source: https://mathoverflow.net/questions/160648
Credit: @jaredwilder

READING CHOICES
- The question's edited dynamics is X_(n+1) = X_n - Phi(alpha X_n) + W_(n+1), for standard normal cumulative distribution Phi and Bernoulli(p) increments.
- The standard normal cumulative distribution Phi(x) is the real measure of the interval (-infinity,x] under gaussianReal 0 1.
- A stationary distribution is represented exactly by equality of the pushforward probability laws of X and the one-step update.
- W is Bool-valued and follows bernoulliMeasure true false p, so if W is true it contributes one, otherwise zero.
- We assume finite first moments of the three summands, because the source explicitly asks for moments of a stationary law; without such assumptions signed expectations need not exist.
- The theorem computes the exact nonlinear stationary moment E[Phi(alpha X)] = p. It does not assert a closed form for the entire stationary distribution or raw power moments.
- This identity applies to any stationary realization with the stated integrability and measurability, and is true regardless of independence beyond the Bernoulli marginal.
-/

open MeasureTheory ProbabilityTheory
namespace OMA.S_mo_160648

noncomputable def normalCDF (x : ℝ) : ℝ :=
  ((gaussianReal 0 1) (Set.Iic x)).toReal

/-- A finite-first-moment stationary law for the edited Bernoulli-driven nonlinear recursion has E[Phi(alpha X)] equal to p. -/
theorem main :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
      (α : ℝ) (p : unitInterval) (X : Ω → ℝ) (W : Ω → Bool),
      Integrable X μ →
      Integrable (fun ω => normalCDF (α * X ω)) μ →
      Integrable (fun ω => if W ω then (1 : ℝ) else 0) μ →
      Measurable X → Measurable W →
      Measurable (fun ω => X ω - normalCDF (α * X ω) +
        if W ω then (1 : ℝ) else 0) →
      Measure.map (fun ω => X ω - normalCDF (α * X ω) +
        if W ω then (1 : ℝ) else 0) μ = Measure.map X μ →
      Measure.map W μ = bernoulliMeasure true false p →
      (∫ ω, normalCDF (α * X ω) ∂μ) = (p : ℝ) := by
  sorry

end OMA.S_mo_160648
