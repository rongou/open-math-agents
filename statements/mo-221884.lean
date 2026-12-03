import Mathlib

/-!
# Curvature numerator for the monkey saddle
MathOverflow question 221884 discusses the graph of Re(x+iy)³ and asks about
constant negative curvature. Using its standard partial derivative formulas,
we verify the Hessian determinant and squared-gradient identities. The
curvature numerator is strictly negative away from the origin and zero at
it, so the unmodified monkey saddle does not have constant negative Gaussian
curvature. Derivative and differential-geometric definitions are not
formalized in this statement.

Source: https://mathoverflow.net/questions/221884
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_221884

theorem main : ∀ x y : ℝ,
    (6*x)*(-6*x)-(-6*y)^2 = -36*(x^2+y^2) ∧
    (3*x^2-3*y^2)^2+(-6*x*y)^2 = 9*(x^2+y^2)^2 ∧
    ((x ≠ 0 ∨ y ≠ 0) → (6*x)*(-6*x)-(-6*y)^2 < 0) := by sorry

end OMA.S_mo_221884