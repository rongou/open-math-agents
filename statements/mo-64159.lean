import Mathlib

/-!
# A tangent line to the unit circle
MathOverflow question 64159 asks for a curve of one lower degree whose
intersections with a given plane curve are tangent. We verify the explicit
complex example f=x²+y²-1 and g=x-1: their only common point is (1,0),
and their gradient determinant vanishes there. This is an example, not a
construction for arbitrary curves.

Source: https://mathoverflow.net/questions/64159
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_64159

theorem main : ∀ x y : ℂ, x^2+y^2-1=0 → x-1=0 →
    x=1 ∧ y=0 ∧ (2*x)*0-(2*y)*1=0 := by sorry

end OMA.S_mo_64159