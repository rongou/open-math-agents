import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Rat.Defs

/-!
# Tamagawa number of GL(n)

Source: https://mathoverflow.net/questions/315757, a comment (score 2) on the question (which
has no answer): "I think the answer is just 1. Since `GL_n = SL_n × 𝔾_m`,
`τ(GL_n) = τ(SL_n) τ(𝔾_m) = 1 × 1 = 1`." The conclusion `τ(GL_n) = 1` is not in question
here; the statement is the decomposition the comment relies on, `GL_n ≅ SL_n × 𝔾_m`.
Credit: @yhay81

Conventions. An isomorphism of algebraic groups over `ℚ` would give, on `ℚ`-points, a group
isomorphism `GL_n(ℚ) ≃* SL_n(ℚ) × ℚˣ`. The statement is that weaker consequence, for every
`n ≥ 1`: `GL (Fin n) ℚ` and `Matrix.SpecialLinearGroup (Fin n) ℚ × ℚˣ` as Mathlib groups. So a
disproof of it refutes the comment's decomposition.

Not stated here: the value of the Tamagawa number of `GL_n` (the question; it is `1` by Ono and
Oesterlé), and the fact that `GL_n` and `SL_n × 𝔾_m` are isogenous.
-/

namespace OMA.S_mo_315757

/-- The comment's decomposition `GL_n = SL_n × 𝔾_m`, on `ℚ`-points. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      Nonempty (GL (Fin n) ℚ ≃* (Matrix.SpecialLinearGroup (Fin n) ℚ × ℚˣ)) := by
  sorry

end OMA.S_mo_315757
