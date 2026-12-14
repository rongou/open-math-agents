import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.Defs

open MeasureTheory Real

namespace OMA.S_mo_443003

/-- The Wirtinger derivative `∂w/∂z̄ = (1/2) (∂w/∂x + i ∂w/∂y)`. -/
noncomputable def dbar (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ w z 1 + Complex.I * fderiv ℝ w z Complex.I)

/-- The Cauchy transform `w₁(z) = -(1/π) ∫_𝔻 u(ζ) / (ζ - z) dV(ζ)` on the unit disk `𝔻`. -/
noncomputable def cauchyTransform (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(π : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1, u ζ / (ζ - z)

/-- The Bergman kernel `K(z, ζ) = 1 / (π (1 - z ζ̄)²)` on the unit disk `𝔻`. -/
noncomputable def bergmanKernel (z ζ : ℂ) : ℂ :=
  ((π : ℂ) * (1 - z * starRingEnd ℂ ζ) ^ 2)⁻¹

/-- The Bergman projection `(P w)(z) = ∫_𝔻 K(z, ζ) w(ζ) dV(ζ)` on the unit disk `𝔻`. -/
noncomputable def bergmanProj (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ in Metric.ball (0 : ℂ) 1, bergmanKernel z ζ * w ζ

/-- The canonical solution candidate
`w₀(z) = -(1/π) ∫_𝔻 ((1 - |ζ|²) u(ζ)) / ((1 - ζ̄ z)(ζ - z)) dV(ζ)` on the unit disk `𝔻`. -/
noncomputable def canonicalSol (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(π : ℂ)⁻¹ *
    ∫ ζ in Metric.ball (0 : ℂ) 1,
      ((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))

/-- Canonical solution of the `∂̄`-equation on the unit disk `𝔻` (MO 443003):
for every bounded `C¹` function `u : ℂ → ℂ` on `𝔻 = Metric.ball 0 1`,
1. `canonicalSol u z = cauchyTransform u z - bergmanProj (cauchyTransform u) z` for all `z ∈ 𝔻`;
2. `canonicalSol u` is `ℝ`-differentiable on `𝔻` and satisfies `∂(canonicalSol u)/∂z̄ = u` on `𝔻`;
3. `canonicalSol u` is orthogonal in `L²(𝔻)` to the Bergman space
   `ℋ(𝔻) = {h holomorphic on 𝔻 | h ∈ L²(𝔻)}`, i.e., `∫_𝔻 w₀(z) h̄(z) dV(z) = 0`. -/
theorem main :
    ∀ u : ℂ → ℂ,
      ContDiffOn ℝ 1 u (Metric.ball (0 : ℂ) 1) →
      (∃ M : ℝ, ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖u ζ‖ ≤ M) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        canonicalSol u z = cauchyTransform u z - bergmanProj (cauchyTransform u) z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        DifferentiableAt ℝ (canonicalSol u) z ∧ dbar (canonicalSol u) z = u z) ∧
      (∀ h : ℂ → ℂ,
        DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) →
        MemLp h 2 (volume.restrict (Metric.ball (0 : ℂ) 1)) →
        ∫ z in Metric.ball (0 : ℂ) 1, canonicalSol u z * starRingEnd ℂ (h z) = 0) := by
  sorry

end OMA.S_mo_443003
