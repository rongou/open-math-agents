import Mathlib

/-!
# A question about Mobius inversion

Source: https://mathoverflow.net/questions/38411
Credit: @bry789123-star

The post considers coefficients `lambda(d)` and the function `f(n) = sum_{d | n} lambda(d)`.
One of its examples: take `lambda` to be the indicator of the products of `k` distinct primes;
then `f(n) = binom(m, k)`, where `m` is the number of distinct prime divisors of `n`.
That example is what is stated here, for every `k` and every positive integer `n`.
The post's wider question (an uncertainty principle for such `lambda`) is not what is stated.
-/

namespace OMA.S_mo_38411

open Classical in
/-- `lam k d` is `1` if `d` is a product of `k` distinct primes, and `0` otherwise. -/
noncomputable def lam (k d : ℕ) : ℕ :=
  if ∃ s : Finset ℕ, s.card = k ∧ (∀ p ∈ s, p.Prime) ∧ ∏ p ∈ s, p = d then 1 else 0

theorem main : ∀ k n : ℕ, 0 < n →
    ∑ d ∈ n.divisors, lam k d = (n.primeFactors.card).choose k := by
  sorry

end OMA.S_mo_38411
