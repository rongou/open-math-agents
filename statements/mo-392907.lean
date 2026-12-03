import Mathlib

namespace OMA.S_mo_392907

/-- https://mathoverflow.net/questions/392907
Every Lipschitz function satisfies the Zygmund second-difference estimate.
Thus bounded Lipschitz functions lie in the class defined in the question.
No Littlewood-Paley projection estimate is asserted.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (f : ℝ → ℝ) (K : ℝ),
    (∀ x y, |f x - f y| ≤ K * |x - y|) →
    ∀ x h : ℝ, h ≠ 0 →
      |f (x - h) + f (x + h) - 2 * f x| / |h| ≤ 2 * K := by
  sorry

end OMA.S_mo_392907