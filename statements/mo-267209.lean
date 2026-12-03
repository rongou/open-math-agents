import Mathlib

/-!
Source: https://mathoverflow.net/questions/267209
Formalization: AI-generated with Codex, submitted by @Genbox.

For integers 2 ≤ p ≤ q ≤ r with 1/p+1/q+1/r < 1, the deficit from 1 is at least 1/42, with equality for (2,3,7). Half this deficit is 1/84, the reflected triangle-orbifold value mentioned in the question. This theorem is the arithmetic triangle-group calculation, not a classification of hyperbolic orbifolds.
-/
namespace OMA.S_mo_267209

theorem main :
    (∀ p q r : ℕ, 2 ≤ p → p ≤ q → q ≤ r →
      (1 : ℚ) / p + 1 / q + 1 / r < 1 →
      (1 : ℚ) / 42 ≤ 1 - ((1 : ℚ) / p + 1 / q + 1 / r)) ∧
    1 - ((1 : ℚ) / 2 + 1 / 3 + 1 / 7) = 1 / 42 := by sorry

end OMA.S_mo_267209