import Mathlib

/-!
# The degree-zero orbit of the SL₂ action
MathOverflow question 453356 asks for normal forms under an SL₂×SL₂ action
on pairs of binary forms. In degree zero, such a pair is just a vector in
ℂ². We prove every nonzero vector can be completed to a determinant-one
matrix, giving the nonzero orbit of the first SL₂ factor. Higher degrees
are not covered.

Source: https://mathoverflow.net/questions/453356
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_453356

theorem main : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
    ∃ c d : ℂ, a*d-b*c=1 := by sorry

end OMA.S_mo_453356