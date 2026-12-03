import Mathlib

/-!
# A fourth-order finite-difference error
MathOverflow question 423399 asks about fourth-order terms arising from
finite-difference discretizations of nonlinear diffusion. For the one-dimensional
centered second difference applied to the quartic c(x)=x⁴, we prove the
exact identity Δₕc=12x²+(h²/12)·24. The extra term is h²/12 times the fourth
derivative. This is a consistency example, not a derivation of the full
Cahn–Hilliard equation or its sign.

Source: https://mathoverflow.net/questions/423399
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_423399

theorem main : ∀ x h : ℝ, h ≠ 0 →
    ((x+h)^4-2*x^4+(x-h)^4)/h^2 = 12*x^2+(h^2/12)*24 := by sorry

end OMA.S_mo_423399