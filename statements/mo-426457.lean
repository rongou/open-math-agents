import Mathlib

namespace OMA.S_mo_426457

/-- On the open unit disk, the smooth harmonic function `u(x,y) = x²-y²`
    has a non-convex superlevel set. Thus, without boundary assumptions,
    even `f = 0` does not force convex superlevels.
    Source: https://mathoverflow.net/questions/426457
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2) ∧
      (∀ x y, deriv (deriv (fun t => u t y)) x +
        deriv (deriv (fun t => u x t)) y = 0) ∧
      ∃ p q : ℝ × ℝ,
        p.1 ^ 2 + p.2 ^ 2 < 1 ∧ q.1 ^ 2 + q.2 ^ 2 < 1 ∧
        (1 : ℝ) / 8 ≤ u p.1 p.2 ∧ (1 : ℝ) / 8 ≤ u q.1 q.2 ∧
        ¬ (1 : ℝ) / 8 ≤ u ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) := by
  sorry

end OMA.S_mo_426457