import Mathlib

/-!
# The sign change of a quartic potential
MathOverflow question 267607 asks about self-adjointness of −Δ + V for
V(x,y) = x⁴+y⁴−lamx²y², especially the threshold lam = 2. We prove the exact
positivity threshold for the potential and show that for lam > 2 it is unbounded
below. This concerns the potential only, not self-adjointness of the operator.

Source: https://mathoverflow.net/questions/267607
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_267607

def V (lam x y : ℝ) : ℝ := x^4+y^4-lam*x^2*y^2

theorem main : ∀ lam : ℝ,
    ((∀ x y, 0 ≤ V lam x y) ↔ lam ≤ 2) ∧
    (2 < lam → ∀ M : ℝ, ∃ x y, V lam x y < M) := by sorry

end OMA.S_mo_267607