import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Symmetric α-stable Lévy OU characteristic function and exponent integral
Source: https://mathoverflow.net/questions/376961 (question body)

Let `α, σ, μ > 0`.
1. The symmetric `α`-stable characteristic function
   `φ t u := Real.exp (-t * |σ * u| ^ α)` satisfies `φ 0 u = 1`, `φ t 0 = 1`,
   `φ t (-u) = φ t u`, and the convolution semigroup property
   `φ t₁ u * φ t₂ u = φ (t₁ + t₂) u`.
2. The Ornstein-Uhlenbeck stationary exponent integral satisfies
   `∫ s in Set.Ioi (0 : ℝ), |Real.exp (-μ * s) * σ * u| ^ α = |σ * u| ^ α / (α * μ)`
   (yielding the stationary `SαS` characteristic function
   `exp (-|σ * u| ^ α / (α * μ))`).

Credit: @yhay81

This formalizes the characteristic-function semigroup properties and the stationary
exponent integral for the linear symmetric `α`-stable Ornstein-Uhlenbeck SDE
`dX_t = -λ X_t dt + σ dL_t^α` from the question body; it does not address general
nonlinear drifts `f(X_t)`.
-/

namespace OMA.S_mo_376961

theorem main :
    ∀ (α σ μ : ℝ), 0 < α → 0 < σ → 0 < μ →
      (∀ u : ℝ, Real.exp (-(0 : ℝ) * |σ * u| ^ α) = 1) ∧
      (∀ t : ℝ, Real.exp (-t * |σ * 0| ^ α) = 1) ∧
      (∀ t u : ℝ, Real.exp (-t * |σ * (-u)| ^ α) = Real.exp (-t * |σ * u| ^ α)) ∧
      (∀ t₁ t₂ u : ℝ,
        Real.exp (-t₁ * |σ * u| ^ α) * Real.exp (-t₂ * |σ * u| ^ α) =
          Real.exp (-(t₁ + t₂) * |σ * u| ^ α)) ∧
      (∀ u : ℝ,
        ∫ s in Set.Ioi (0 : ℝ), |Real.exp (-μ * s) * σ * u| ^ α = |σ * u| ^ α / (α * μ)) := by
  sorry

end OMA.S_mo_376961
