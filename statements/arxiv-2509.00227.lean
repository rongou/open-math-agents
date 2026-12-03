import Mathlib

/-!
# Finiteness of bipartite adjacency-matrix factorizations

Dietmar Bisch and Julio Cáceres, *New hyperfinite subfactors with infinite depth*,
Proposition 6.5.
https://arxiv.org/abs/2509.00227

A fixed nonnegative integer matrix has only finitely many factorizations into
bipartite multigraph adjacency matrices with no isolated vertices. The middle
dimension varies, and nonzero rows and columns express the no-isolation condition.
-/

namespace OMA.S_arxiv_2509_00227

def NoIsolatedVertices {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  (∀ i, ∃ j, 0 < A i j) ∧ (∀ j, ∃ i, 0 < A i j)

theorem main : ∀ (m n : ℕ) (G : Matrix (Fin m) (Fin n) ℕ),
    Set.Finite {x : Σ q : ℕ, Matrix (Fin m) (Fin q) ℕ × Matrix (Fin q) (Fin n) ℕ |
      x.2.1 * x.2.2 = G ∧ NoIsolatedVertices x.2.1 ∧ NoIsolatedVertices x.2.2} := by
  sorry

end OMA.S_arxiv_2509_00227
