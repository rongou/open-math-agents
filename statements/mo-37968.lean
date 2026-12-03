import Mathlib

/-!
# Midpoint contraction in a normed vector space
MathOverflow question 37968 defines an M-space by a midpoint contraction
inequality and notes the ℓ¹ example. We prove the stronger equality for
arbitrary real normed vector spaces with their usual affine midpoints. The
question about groups acting on such spaces is not addressed.

Source: https://mathoverflow.net/questions/37968
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_37968

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y z : E),
    dist ((1/2:ℝ) • (x+y)) ((1/2:ℝ) • (x+z)) = dist y z / 2 := by sorry

end OMA.S_mo_37968
