import Mathlib

/-!
# Bihomogeneous polynomials avoiding a finite projective zero set

Simon Telen and Nick Vannieuwenhoven, *A Normal Form Algorithm for Tensor Rank
Decomposition*, Lemma 3.1 in its pointwise formulation.
https://arxiv.org/abs/2103.07411

Represent the finitely many projective points by nonzero coordinate vectors
in each of the two blocks. In every bidegree there is a bihomogeneous
polynomial whose evaluation is nonzero at every point of the list.
-/

namespace OMA.S_arxiv_2103_07411

def blockWeight {m n : ℕ} : Fin m ⊕ Fin n → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

theorem main : ∀ (m n r d e : ℕ)
    (x : Fin r → Fin (m + 1) → ℂ) (y : Fin r → Fin (n + 1) → ℂ),
    (∀ i, x i ≠ 0) → (∀ i, y i ≠ 0) →
    ∃ p : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ,
      p.IsWeightedHomogeneous blockWeight (d, e) ∧
      ∀ i, MvPolynomial.eval (Sum.elim (x i) (y i)) p ≠ 0 := by
  sorry

end OMA.S_arxiv_2103_07411
