import Mathlib

/-!
# The radial flux for a weighted Laplace equation
MathOverflow question 425232 gives u(r) = c₁r^(2−n−α)+c₂ as a radial
solution for weight r^α. We verify that its radial flux
r^(n−1+α)u′(r) is constant on r > 0. This is the one-dimensional radial ODE
behind the stated solution; it does not formalize the distributional fundamental
solution on Euclidean space.

Source: https://mathoverflow.net/questions/425232
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_425232

theorem main : ∀ (n α c₁ c₂ r : ℝ), 0 < r →
    r ^ (n-1+α) * deriv (fun t : ℝ => c₁ * t ^ (2-n-α) + c₂) r =
      c₁ * (2-n-α) := by sorry

end OMA.S_mo_425232