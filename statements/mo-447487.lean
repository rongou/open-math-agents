import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Real.Basic

/-! # Ramanujan graphs in Polynomial time (trivial eigenvalue and spectral bound for d-regular graphs)
Source: https://mathoverflow.net/questions/447487
Credit: @yhay81

Ramanujan graphs are `d`-regular graphs whose nontrivial adjacency eigenvalues
satisfy `|λ| ≤ 2 √(d - 1)`, where the trivial eigenvalue of any `d`-regular graph
is `d` and every eigenvalue lies in `[-d, d]`.

We formalize these two baseline spectral facts for any finite `d`-regular simple
graph `G` on a vertex type `V`:
1. The all-ones vector `fun _ => (1 : ℝ)` is an eigenvector of `G.adjMatrix ℝ`
   with eigenvalue `(d : ℝ)`, i.e. `(G.adjMatrix ℝ).mulVec (fun _ => 1) = (d : ℝ) • (fun _ => 1)`.
2. Every real eigenvalue `λ : ℝ` of `G.adjMatrix ℝ` (i.e. there exists a nonzero
   vector `x : V → ℝ` with `(G.adjMatrix ℝ).mulVec x = λ • x`) satisfies `|λ| ≤ (d : ℝ)`.
-/
namespace OMA.S_mo_447487

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      G.IsRegularOfDegree d →
      (G.adjMatrix ℝ).mulVec (fun _ => (1 : ℝ)) = (d : ℝ) • (fun _ => (1 : ℝ)) ∧
      (∀ (μ : ℝ) (x : V → ℝ), x ≠ 0 →
        (G.adjMatrix ℝ).mulVec x = μ • x → |μ| ≤ (d : ℝ)) := by
  sorry

end OMA.S_mo_447487
