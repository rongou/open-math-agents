import Mathlib

/-!
# A237283: Primes p with prime(prime(p)) + 2 also prime.

Source: https://oeis.org/A237283
(the conjecture itself is recorded in https://oeis.org/A237253)

The entry A237283 (Zhi-Wei Sun, Feb 05 2014) lists the primes `p` such that
`prime(prime(p)) + 2` is also prime, and its only open claim is the comment
"This sequence is interesting because of the conjecture in A237253."

The conjecture in A237253 (Zhi-Wei Sun) has two parts:
(i) a(n) > 0 for all n > 7, where a(n) counts the ways to write n = k + m with k, m > 0 such
    that phi(k) - 1, phi(k) + 1 and prime(prime(prime(m))) - 2 are all prime;
(ii) "Any integer n > 22 can be written as k + m with k > 0 and m > 0 such that prime(k) + 2
    and prime(prime(prime(m))) - 2 are both prime."

Which part is stated. `main` states part (ii), exactly as A237253 words it. A237283 points to
the conjecture as a whole; part (i), about A237253's own counting function with Euler's
totient, is already the statement of `oeis-a237253`, so this file states the remaining part
(ii), which like A237283 pairs twin-prime conditions `prime(j) + 2` with iterated prime indices
`prime(prime(prime(m)))`. A237253 notes that either part implies the twin prime conjecture, so
part (ii) is open.

Conventions.
* `prime j` is the `j`-th prime with `prime 1 = 2` (as in the OEIS), i.e.
  `Nat.nth Nat.Prime (j - 1)` in Mathlib's 0-indexed `Nat.nth`. It is only applied to
  positive indices here (`k > 0`, `m > 0`, and every prime is positive), so the `j - 1` is exact.
* "Any integer n > 22" ranges over natural numbers `n` with `22 < n`; `k` and `m` are positive
  natural numbers with `n = k + m`.
* For `m ≥ 1`, `prime (prime (prime m)) ≥ prime (prime (prime 1)) = prime 3 = 5`, so the
  natural subtraction `prime (prime (prime m)) - 2` is exact (never truncated).
* Numerically (checked for n ≤ 2000) the integers n ≥ 2 with no such representation are
  2, 7, 9, 12, 22, which is why the bound is n > 22.
-/

namespace OMA.S_oeis_a237283

/-- `prime j`: the `j`-th prime, 1-indexed, so `prime 1 = 2`, `prime 2 = 3`, `prime 3 = 5`. -/
noncomputable def prime (j : ℕ) : ℕ := Nat.nth Nat.Prime (j - 1)

/-- Sun's conjecture, part (ii) of the conjecture in OEIS A237253: every integer `n > 22` can be
written as `n = k + m` with `k > 0` and `m > 0` such that `prime(k) + 2` and
`prime(prime(prime(m))) - 2` are both prime. -/
theorem main : ∀ n : ℕ, 22 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧
    (prime k + 2).Prime ∧ (prime (prime (prime m)) - 2).Prime := by
  sorry

end OMA.S_oeis_a237283
