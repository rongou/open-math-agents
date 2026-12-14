import Mathlib

/-!
# The quotient (x^n - 1) / (n (x - 1)) is 1 modulo n^k when n is odd and n^k divides x - 1

Source: https://arxiv.org/abs/2007.08819, Lemma 15 (François Digne and Jean Michel,
"Commutation of Shintani descent and Jordan decomposition")

Lemma 15 of the paper: let n be odd, k > 0, and let εq (with ε = ±1 and q a prime power) satisfy
n^k ∣ εq - 1. Then ((εq)^n - 1) / (n (εq - 1)) is an integer congruent to 1 modulo n^k.

Modelling notes. The lemma is stated here for an arbitrary integer x in place of εq (the paper's
case is x = q or x = -q), and for an arbitrary odd natural number n (in the paper n is moreover
prime in that section, which the lemma does not need). The quotient (x^n - 1) / (x - 1) is
written as the geometric sum 1 + x + ... + x^(n-1), as in the paper's proof, so that the case
x = 1 needs no convention; the second conjunct records that the same witness t gives the
factorisation x^n - 1 = n (x - 1) (1 + n^k t), i.e. the quotient form of the paper. This is a
proved auxiliary lemma of the paper, not a conjecture.
-/

namespace OMA.S_arxiv_2007_08819

theorem main : ∀ n k : ℕ, Odd n → 0 < k → ∀ x : ℤ, (n : ℤ) ^ k ∣ x - 1 →
    ∃ t : ℤ, (∑ i ∈ Finset.range n, x ^ i) = n * (1 + (n : ℤ) ^ k * t) ∧
      x ^ n - 1 = n * (x - 1) * (1 + (n : ℤ) ^ k * t) := by
  sorry

end OMA.S_arxiv_2007_08819
