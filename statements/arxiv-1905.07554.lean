import Mathlib

/-!
# Iterated degree-zero brackets in a polynomially graded Lie algebra

Robert I McLachlan and Ander Murua, *The Lie algebra of classical mechanics*,
Section 2.1, equation (5).
https://arxiv.org/abs/1905.07554

Bracketing with a degree-zero element lowers a positive degree by one.
Since the degree-zero piece is abelian, `n + 1` nested degree-zero brackets
kill every element of degree `n`. The list permits a different left entry at
each bracket.
-/

namespace OMA.S_arxiv_1905_07554

theorem main : ∀ {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (G : ℕ → Submodule ℝ L) [DirectSum.Decomposition G],
    (∀ m n : ℕ, (0 < m ∨ 0 < n) →
      ∀ x ∈ G m, ∀ y ∈ G n, ⁅x, y⁆ ∈ G (m + n - 1)) →
    (∀ x ∈ G 0, ∀ y ∈ G 0, ⁅x, y⁆ = 0) →
    ∀ (n : ℕ) (xs : List L), xs.length = n + 1 →
    (∀ x ∈ xs, x ∈ G 0) → ∀ y : L, y ∈ G n →
    xs.foldr (fun x z => ⁅x, z⁆) y = 0 := by
  sorry

end OMA.S_arxiv_1905_07554
