import Mathlib

/-!
# Cancellation of the u term in a Lyapunov derivative

Source: https://mathoverflow.net/questions/416101

The final question asks why the coefficient of u does not simplify to zero
when the posted Lyapunov weights are substituted. The starred compartment
values in those weights are evaluated at equilibrium.

Formalization notes
* S, V, L, I, and T are the five starred compartment values. The two
  balance equations are from the L and I equations of the
  Liu–Zhang model used by Gao and Huang, reproduced as (1.1) at
  https://pmc.ncbi.nlm.nih.gov/articles/PMC7117058/.
* The formula uses the posted weights m₁, m₂, m₄, and m₅, the weights
  appearing in the coefficient of u after substitution.
* The two denominators are nonzero for the endemic-equilibrium parameters.
  The remaining balance equations are unnecessary for this cancellation.
* Main states that the coefficient of u vanishes under the balance
  equations. A disproof would produce values satisfying these equations
  and nonzero denominators for which the coefficient is nonzero.
-/

namespace OMA.S_mo_416101

def weightDenominator (μ δ ℓ : ℝ) : ℝ :=
  (1 - ℓ) * (μ + δ) + δ * ℓ

noncomputable def uCoefficient (S V I T ℓ β ρ₁ ρ₂ μ δ ρ α γ : ℝ) : ℝ :=
  let D := weightDenominator μ δ ℓ
  let m₁ := S
  let m₂ := δ * V / D
  let m₄ := (μ + δ) * I / D
  let m₅ := (ρ₁ * β * S * T + ρ₁ * β * ρ₂ * (δ * V * T / D) +
    ρ * δ * T / D) / (μ + ρ)
  m₁ * β * I + m₂ * ρ₂ * β * I - m₄ * (μ + α + γ) + m₅ * (μ + ρ)

theorem main : ∀ (S V L I T ℓ β ρ₁ ρ₂ μ δ ρ α γ : ℝ),
    weightDenominator μ δ ℓ ≠ 0 →
    μ + ρ ≠ 0 →
    ℓ * β * S * (I + ρ₁ * T) + ρ₂ * β * V * (I + ρ₁ * T) -
      (μ + δ) * L + ρ * T = 0 →
    (1 - ℓ) * β * S * (I + ρ₁ * T) + δ * L - (μ + α + γ) * I = 0 →
    uCoefficient S V I T ℓ β ρ₁ ρ₂ μ δ ρ α γ = 0 := by
  sorry

end OMA.S_mo_416101
