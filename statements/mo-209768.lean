import Mathlib

namespace OMA.S_mo_209768

/-- https://mathoverflow.net/questions/209768
For an affine initial graph, arc length is a bijective linear parameter and the
curvature is identically zero. Hence the iteration reaches the zero function
in one step and stays there. This treats the affine initial-data case.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ a b : ℝ,
    (∀ x : ℝ, deriv (deriv (fun t : ℝ => a * t + b)) x /
      (1 + (deriv (fun t : ℝ => a * t + b) x) ^ 2) ^ (3 / 2 : ℝ) = 0) ∧
    (∀ s : ℝ, ∃! x : ℝ,
      (∫ t in (0 : ℝ)..x, Real.sqrt (1 + (deriv (fun u : ℝ => a * u + b) t) ^ 2)) = s) := by
  sorry

end OMA.S_mo_209768