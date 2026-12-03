import Mathlib

/-!
Source: https://mathoverflow.net/questions/248770
Formalization: AI-generated with Codex, submitted by @Genbox.

For a single interval, the first two Dirichlet eigenvalues are (π/ℓ)² and (2π/ℓ)². Their reduced feasible set lies on the convex ray y = 4x. This formalizes the eigenvalue algebra and convexity of that ray, not the spectral formula or the planar problem.
-/
namespace OMA.S_mo_248770

theorem main :
    (∀ c : ℝ, Convex ℝ {p : ℝ × ℝ | c ≤ p.1 ∧ p.2 = 4 * p.1}) ∧
    (∀ l : ℝ, 0 < l → 0 < (Real.pi / l) ^ 2 ∧
      (2 * Real.pi / l) ^ 2 = 4 * (Real.pi / l) ^ 2) := by sorry

end OMA.S_mo_248770