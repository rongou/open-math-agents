import Mathlib

/-!
# Counting distinct Abelian word products

Hariharan Narayanan, *On the distribution of random words in a compact Lie group*,
Section 4, the word-count bound preceding (4.1).
https://arxiv.org/abs/1804.07146

For an alphabet of generators and their inverses, each word evaluates in an
Abelian group using only its letter multiplicities. The number of distinct
evaluations is at most the multiset count for an alphabet of twice the size.
-/

namespace OMA.S_arxiv_1804_07146

open scoped BigOperators

noncomputable def wordProducts {G : Type*} [CommGroup G] {k : ℕ}
    (g : Fin k → G) (ℓ : ℕ) : Finset G := by
  classical
  exact Finset.univ.image fun w : Fin ℓ → Fin k ⊕ Fin k =>
    ∏ i, Sum.elim g (fun j => (g j)⁻¹) (w i)

theorem main : ∀ {G : Type*} [CommGroup G] (k ℓ : ℕ) (g : Fin k → G),
    (wordProducts g ℓ).card ≤ (2 * k + ℓ - 1).choose ℓ := by
  sorry

end OMA.S_arxiv_1804_07146
