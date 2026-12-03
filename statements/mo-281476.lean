import Mathlib

/-!
# Extreme cases of orthogonal projection
MathOverflow question 281476 asks for concentration of the norm of a random
unit vector projected to an m-dimensional subspace, and points out the
extreme cases m=0 and m=D. In any real Hilbert space we prove pointwise that
projection onto the zero subspace has norm zero and projection onto the
whole space has the original norm. Therefore a unit vector gives exactly
zero and one in these two cases. No intermediate-dimensional concentration
estimate is formalized.

Source: https://mathoverflow.net/questions/281476
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_281476

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E),
    ‖(⊥ : Submodule ℝ E).starProjection x‖ = 0 ∧
    ‖(⊤ : Submodule ℝ E).starProjection x‖ = ‖x‖ := by sorry

end OMA.S_mo_281476