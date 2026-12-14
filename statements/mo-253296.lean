import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Permuting rows and columns of an adjacency matrix and graph automorphisms

Source: https://mathoverflow.net/questions/253296 (question body).
Credit: @yhay81

The question discusses permuting the rows and columns of the adjacency matrix of an
undirected graph to reveal symmetries. Formally, for a finite simple graph `G` on `V`,
a permutation `σ : Equiv.Perm V`, and a nontrivial commutative ring `R` (such as `ℝ`),
conjugating `G.adjMatrix R` by the permutation matrix `P = σ.permMatrix R` yields the
adjacency matrix of the relabeled graph `G.comap σ`, and `P` commutes with `G.adjMatrix R`
if and only if `σ` is an automorphism of `G`.

Not stated here: the open-ended question asking for names and unifying principles relating
symmetric adjacency matrix permutations and 3D spring embeddings.
-/

namespace OMA.S_mo_253296

theorem main :
    ∀ (V R : Type) [Fintype V] [DecidableEq V] [CommRing R] [Nontrivial R]
      (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Equiv.Perm V),
      let P := σ.permMatrix R
      P * G.adjMatrix R * P.transpose = (G.comap σ).adjMatrix R ∧
      (P * G.adjMatrix R = G.adjMatrix R * P ↔
        ∀ u v : V, G.Adj u v ↔ G.Adj (σ u) (σ v)) := by
  sorry

end OMA.S_mo_253296
