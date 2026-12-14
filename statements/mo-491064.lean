import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Holomorphicity of the Cauchy transform on the open unit disc

Source: https://mathoverflow.net/questions/491064 (question body).

For an integrable function `f ∈ L¹(𝕋)` on the unit circle `𝕋 = {z ∈ ℂ | |z| = 1}`, the question
considers the Cauchy transform
`K(f)(z) = (1 / (2πi)) ∫_𝕋 f(τ) / (τ - z) dτ`
and recalls that `K(f)` is holomorphic on the open unit disc `𝔻 = {z ∈ ℂ | |z| < 1}`.

This formalization parametrizes `𝕋` by `θ ↦ exp(i θ)` on `[0, 2π]` and states that for every
function `f : ℝ → ℂ` integrable on `Set.Ioc 0 (2 * Real.pi)`, the Cauchy transform `cauchyTransform f`
is complex-differentiable (`DifferentiableOn ℂ`) on `{z : ℂ | ‖z‖ < 1}`.

Credit: @yhay81

Not stated here: the open questions on boundary limits along rectifiable Jordan curves and
Hardy space `H^p(D)` membership for general rectifiable Jordan curves `C ≠ 𝕋`.
-/

namespace OMA.S_mo_491064

open MeasureTheory

/-- The Cauchy transform `K(f)(z)` of a function `f : ℝ → ℂ` on the unit circle `θ ↦ exp(i θ)`. -/
noncomputable def cauchyTransform (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f θ / (Complex.exp (Complex.I * (θ : ℂ)) - z) *
        (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))

/-- For any `f : ℝ → ℂ` integrable on `Set.Ioc 0 (2 * Real.pi)`, its Cauchy transform
`cauchyTransform f` is holomorphic (`DifferentiableOn ℂ`) on the open unit disc `{z | ‖z‖ < 1}`. -/
theorem main :
    ∀ f : ℝ → ℂ, IntegrableOn f (Set.Ioc 0 (2 * Real.pi)) volume →
      DifferentiableOn ℂ (cauchyTransform f) {z : ℂ | ‖z‖ < 1} := by
  sorry

end OMA.S_mo_491064
