import Mathlib

/-!
# Unit-sphere curvature identity
MathOverflow question 123038 asks about solutions of the unit Gaussian
curvature equation. On the open unit disk, the upper hemisphere
v=√(1-x²-y²) is a classical solution. We verify the algebraic identity
obtained from its derivative formulas: the Hessian determinant divided by
(1+vₓ²+vᵧ²)² equals one. The derivative formulas and multivalued solutions
are not formalized here.

Source: https://mathoverflow.net/questions/123038
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_123038

theorem main : ∀ x y : ℝ, x^2+y^2 < 1 →
    (((1-y^2)*(1-x^2)-(x*y)^2) / (1-x^2-y^2)^3) /
      (1+(x^2+y^2)/(1-x^2-y^2))^2 = 1 := by sorry

end OMA.S_mo_123038