import Mathlib

/-!
# Finite Laurent form of the charged partition character

Andrei Grekov and Nikita Nekrasov, *Noncommutative Jacobi identity, and gauge
theory*, Section 2.2, equation (10) of the boson-fermion correspondence lemma.
https://arxiv.org/abs/2411.17144

The parts are indexed from zero and vanish from row `N` onward. The
normalized character on the left is written by subtracting the charged
vacuum from the expansion (8) and then adding its normalized contribution
`T M`. Each box in the Young diagram contributes its content on the right.
-/

namespace OMA.S_arxiv_2411_17144

open scoped BigOperators
open LaurentPolynomial

theorem main : ∀ (M : ℤ) (parts : ℕ → ℕ) (N : ℕ),
    Antitone parts → (∀ i ≥ N, parts i = 0) →
    (T M : LaurentPolynomial ℤ) + (1 - T (-1)) *
      (∑ i ∈ Finset.range N, (T (M + (parts i : ℤ) - i) - T (M - i))) =
    T M * (1 - (1 - T 1) * (1 - T (-1)) *
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i))) := by
  sorry

end OMA.S_arxiv_2411_17144
