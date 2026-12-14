import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Basic Hodge-theoretic properties of the graph Laplacian

Source: https://mathoverflow.net/questions/484670 (question body, Hodge theory perspective).
In discussing the analogy between the Jacobian of an algebraic curve and the Jacobian /
sandpile group of a finite graph (defined as a cokernel of the graph Laplacian), the
question notes that on a graph the Laplacian reduces to a finite-dimensional operator on
functions on vertices.

Conventions: For a finite simple graph `G` on `V` (`Fintype V`, `DecidableEq V`,
`DecidableRel G.Adj`), `G.lapMatrix ℝ` is its real Laplacian matrix. We prove that
`G.lapMatrix ℝ` is symmetric, has quadratic form
`x ⬝ᵥ (G.lapMatrix ℝ).mulVec x = (1 / 2) * ∑ u, ∑ v, if G.Adj u v then (x u - x v)^2 else 0 ≥ 0`,
annihilates the constant-1 vector, has kernel consisting of functions constant on adjacent
vertices (and hence precisely the constant functions when `G.Connected`).

Credit: @yhay81

Not stated: the integer cokernel (sandpile group), Kirchhoff's matrix-tree theorem, and
the question's open inquiry on tropical limits from curve Laplacians to graph Laplacians.
-/

namespace OMA.S_mo_484670

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (G.lapMatrix ℝ).transpose = G.lapMatrix ℝ ∧
      (∀ x : V → ℝ,
        dotProduct x ((G.lapMatrix ℝ).mulVec x) =
          (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0) ∧
        0 ≤ dotProduct x ((G.lapMatrix ℝ).mulVec x)) ∧
      (G.lapMatrix ℝ).mulVec (fun _ => 1) = 0 ∧
      (∀ x : V → ℝ,
        (G.lapMatrix ℝ).mulVec x = 0 ↔ ∀ u v : V, G.Adj u v → x u = x v) ∧
      (G.Connected → ∀ x : V → ℝ,
        (G.lapMatrix ℝ).mulVec x = 0 ↔ ∃ c : ℝ, ∀ v : V, x v = c) := by
  sorry

end OMA.S_mo_484670
