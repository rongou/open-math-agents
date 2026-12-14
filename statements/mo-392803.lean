import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Proof of the link between the Fokker-Planck equation and SDE?

Source: https://mathoverflow.net/questions/392803
Credit: @yhay81

To derive the 1D Fokker-Planck equation
`∂_t p = -∂_x(μ p) + ∂_{xx}(D p)`
from the SDE `dX_t = μ(X_t, t) dt + √(2 D(X_t, t)) dW_t` without invoking the full
Feynman-Kac formula, one applies Itô's formula to a smooth compactly supported test
function `φ` to obtain `(d/dt) ∫ φ p = ∫ (μ φ' + D φ'') p`, and then integrates by parts
once on the drift term and twice on the diffusion term.

We formalize this exact formal-adjoint / integration-by-parts identity on `[a, b]` for
`C^2` functions `μ, D, p, φ` with `φ(a) = φ(b) = φ'(a) = φ'(b) = 0`, together with the
resulting weak Fokker-Planck equation.
-/

namespace OMA.S_mo_392803

theorem main :
    ∀ (a b : ℝ) (μ D p φ : ℝ → ℝ),
      ContDiff ℝ 2 μ →
      ContDiff ℝ 2 D →
      ContDiff ℝ 2 p →
      ContDiff ℝ 2 φ →
      φ a = 0 → φ b = 0 →
      deriv φ a = 0 → deriv φ b = 0 →
      (∫ x in a..b, (μ x * deriv φ x + D x * deriv (deriv φ) x) * p x) =
        ∫ x in a..b, φ x * (-deriv (fun y => μ y * p y) x +
          deriv (deriv (fun y => D y * p y)) x) ∧
      ∀ p_t : ℝ → ℝ, Continuous p_t →
        (∫ x in a..b, φ x * p_t x) =
          (∫ x in a..b, (μ x * deriv φ x + D x * deriv (deriv φ) x) * p x) →
        (∫ x in a..b, φ x * (p_t x + deriv (fun y => μ y * p y) x -
          deriv (deriv (fun y => D y * p y)) x)) = 0 := by
  sorry

end OMA.S_mo_392803
