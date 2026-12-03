import Mathlib

/-!
# Number of nonzero ideals at truncation exponent two

Source: https://mathoverflow.net/questions/329900

The source conjectures that for truncation exponent m = 2 the number of
nonzero ideals is the sum of the Gaussian binomial coefficients in dimension n.

Formalization notes:
* At exponent two, the free associative and commutative polynomial quotients
  agree. The only surviving terms are the constant and linear terms, and a
  product of two linear terms is zero. Thus the common quotient is modeled by
  the trivial square-zero extension of K by the n-dimensional space K^n.
* Nonzero ideals include the unit ideal and exclude the zero ideal.
* The Gaussian sum is the number of all K-linear subspaces of K^n, since its
  summand in dimension k counts the subspaces of dimension k.

The theorem states the proposed count for all finite fields and n ≥ 2.
-/

namespace OMA.S_mo_329900

theorem main : ∀ (K : Type*) [Field K] [Finite K] (n : ℕ), 2 ≤ n →
    Nat.card {I : Ideal (TrivSqZeroExt K (Fin n → K)) // I ≠ ⊥} =
      Nat.card (Submodule K (Fin n → K)) := by
  sorry

end OMA.S_mo_329900
