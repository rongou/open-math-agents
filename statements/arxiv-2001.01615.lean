import Mathlib

/-!
# Flat-cut limits for a parabolic trapezoid

Wesley Hamilton, Jeremy L. Marzuola and Hau-tieng Wu, *On the behavior of
1-Laplacian Ratio Cuts on nearly rectangular domains*, Section 4.2, the two
limits following equation (15).
https://arxiv.org/abs/2001.01615

As the signed sector angle tends to zero, the circular cap contributes
zero area and the signed radius times the angle tends to the chord length.
The chord is the segment from (p, y(p)) to (q, 0) in the parabolic trapezoid.
-/

namespace OMA.S_arxiv_2001_01615

open Filter
open scoped Topology

noncomputable def topEdge (a ε p : ℝ) : ℝ := ε * p ^ 2 + (a - ε) * p + 1 / 2

noncomputable def radius (a ε p q θ : ℝ) : ℝ :=
  √((q - p) ^ 2 + (topEdge a ε p) ^ 2) / (2 * Real.sin (θ / 2))

theorem main : ∀ a ε p q : ℝ,
    Tendsto (fun θ : ℝ ↦ (radius a ε p q θ) ^ 2 * θ / 2 -
      ((q - p) ^ 2 + (topEdge a ε p) ^ 2) / 4 * Real.cot (θ / 2))
      (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun θ : ℝ ↦ radius a ε p q θ * θ) (𝓝[≠] 0)
      (𝓝 √((q - p) ^ 2 + (topEdge a ε p) ^ 2)) := by
  sorry

end OMA.S_arxiv_2001_01615
