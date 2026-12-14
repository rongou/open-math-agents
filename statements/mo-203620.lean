import Mathlib
/-! Trapped billiard trajectories on non-convex billiard tables
https://mathoverflow.net/questions/203620

We exhibit grazing reflections. The table is the connected open subgraph of a smooth function, with boundary parametrized by its graph. The particle travels with constant unit velocity (1,0) on the negative time half-line. At horizontal tangent points this velocity satisfies the reflection law unchanged. -/
namespace OMA.S_mo_203620
open Set Filter Topology

def table (f : ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.2 < f p.1}

theorem main : ∃ (f : ℝ → ℝ) (a : ℕ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ ¬ Convex ℝ (table f) ∧
  StrictMono a ∧ (∀ n, a n < 0) ∧ Tendsto a atTop (𝓝 0) ∧ f 0 = 0 ∧
  (∀ t : ℝ, t < 0 → 0 ≤ f t ∧ (f t = 0 ↔ t ∈ range a)) ∧
  (∀ n, deriv f (a n) = 0) := by sorry
end OMA.S_mo_203620
