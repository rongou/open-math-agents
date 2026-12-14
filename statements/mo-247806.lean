import Mathlib

/-!
# Analytic continuation of composite zeta function

Source: https://mathoverflow.net/questions/247806
Credit: @zarnab222-dev

The question defines C(s) = sum over composite n of 1/n^s and the prime zeta function P(s) = sum over primes p
of 1/p^s, and states that in the half-plane Re(s) > 1 one has 1 + C(s) + P(s) = zeta(s).
This states that identity for every complex s with Re(s) > 1. A composite number is a natural number n > 1 that is
not prime; zeta is Mathlib's riemannZeta, n^s is the complex power, and the sums are unconditional sums (tsum)
over the subtypes of composite numbers and of primes.
-/

namespace OMA.S_mo_247806

theorem main : ∀ s : ℂ, 1 < s.re →
    1 + (∑' n : {n : ℕ // 1 < n ∧ ¬ n.Prime}, 1 / ((n : ℕ) : ℂ) ^ s) +
      (∑' p : {p : ℕ // p.Prime}, 1 / ((p : ℕ) : ℂ) ^ s) = riemannZeta s := by
  sorry

end OMA.S_mo_247806
