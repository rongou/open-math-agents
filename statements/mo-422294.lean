import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Potential scattering for non-decaying potential

Source: https://mathoverflow.net/questions/422294
Credit: @yhay81

The question asks about scattering theory for the 1D Schrödinger operator `-d²/dx² + V`
when `V` has non-zero asymptotes as `|x| → ∞`. Comment [0] notes that the ODE and
Wronskian analysis carry over and points to the step potential `V(x) = 0` (`x < 0`),
`V(x) = V₀` (`x ≥ 0`).

We formalize both parts:
1. **Wronskian constancy**: for any potential `V : ℝ → ℂ`, energy `E : ℂ`, and two
   twice-differentiable solutions `u, v : ℝ → ℂ` of `-u'' + V u = E u` and
   `-v'' + V v = E v` on `ℝ`, the Wronskian `W(x) = u(x) v'(x) - u'(x) v(x)` is
   constant on `ℝ`.
2. **Step-potential scattering (`E > max(0, V₀)`)**: with `k₁ = √E > 0`,
   `k₂ = √(E - V₀) > 0`, reflection amplitude `R = (k₁ - k₂) / (k₁ + k₂)`, and
   transmission amplitude `T = 2 k₁ / (k₁ + k₂)`, the branches
   `ψ₁(x) = exp(i k₁ x) + R exp(-i k₁ x)` and `ψ₂(x) = T exp(i k₂ x)` solve
   `-ψ₁'' = E ψ₁` and `-ψ₂'' + V₀ ψ₂ = E ψ₂`, match to `C¹` at `x = 0`
   (`ψ₁ 0 = ψ₂ 0` and `deriv ψ₁ 0 = deriv ψ₂ 0`), and satisfy probability-flux
   conservation `R² + (k₂ / k₁) T² = 1`.
-/

namespace OMA.S_mo_422294

/-- Wronskian of two functions `u, v : ℝ → ℂ`. -/
noncomputable def wronskian (u v : ℝ → ℂ) (x : ℝ) : ℂ :=
  u x * deriv v x - deriv u x * v x

theorem main :
    (∀ (V : ℝ → ℂ) (E : ℂ) (u v : ℝ → ℂ),
        (∀ x : ℝ, DifferentiableAt ℝ u x) →
        (∀ x : ℝ, DifferentiableAt ℝ v x) →
        (∀ x : ℝ, HasDerivAt (deriv u) ((V x - E) * u x) x) →
        (∀ x : ℝ, HasDerivAt (deriv v) ((V x - E) * v x) x) →
        ∀ x y : ℝ, wronskian u v x = wronskian u v y) ∧
    (∀ (V₀ E : ℝ), 0 < E → V₀ < E →
        let k₁ : ℝ := Real.sqrt E
        let k₂ : ℝ := Real.sqrt (E - V₀)
        let R : ℝ := (k₁ - k₂) / (k₁ + k₂)
        let T : ℝ := (2 * k₁) / (k₁ + k₂)
        let ψ₁ : ℝ → ℂ := fun x =>
          Complex.exp (Complex.I * (k₁ : ℂ) * (x : ℂ)) +
          (R : ℂ) * Complex.exp (-(Complex.I * (k₁ : ℂ) * (x : ℂ)))
        let ψ₂ : ℝ → ℂ := fun x =>
          (T : ℂ) * Complex.exp (Complex.I * (k₂ : ℂ) * (x : ℂ))
        (∀ x : ℝ, HasDerivAt (deriv ψ₁) (-(E : ℂ) * ψ₁ x) x) ∧
        (∀ x : ℝ, HasDerivAt (deriv ψ₂) (((V₀ : ℂ) - (E : ℂ)) * ψ₂ x) x) ∧
        ψ₁ 0 = ψ₂ 0 ∧
        deriv ψ₁ 0 = deriv ψ₂ 0 ∧
        R ^ 2 + (k₂ / k₁) * T ^ 2 = 1) := by
  sorry

end OMA.S_mo_422294
