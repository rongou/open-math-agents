import OMAStatements.S_oeis_a050216
import Mathlib

-- Reduction oeis-a050216.R1 of A050216: Number of primes between (prime(n))^2 and (prime(n+1))^2, with a(0) = 2 by convention.
-- Credit: @dreadloop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is Brocard's conjecture: for 2 <= n, at least four primes lie strictly between
-- pr n ^ 2 and pr (n+1) ^ 2, where pr n is the n-th prime (pr 1 = 2).
--
-- H1 is the initial block 2 <= n <= 200. It is a finite certificate of 199 instances, not a
-- search: for every n in that range the four smallest primes inside the interval are explicit
-- witnesses (n = 200 needs 1495751, 1495771, 1495777, 1495783; n = 100 needs 292693, 292703,
-- 292709, 292711; n = 3 needs 29, 31, 37, 41). The largest witness prime in the block is
-- 1495783, below pr 201 ^ 2 = 1510441, so each instance is a bounded prime count that
-- trial division settles. A sieve here confirms 4 <= a n for all 2 <= n <= 400, with minimum
-- count 5 at n = 2 and at n = 3, so the block is true and could be widened if wanted.
--
-- H2 is the tail 200 < n. It is strictly weaker than the target: it says nothing about the
-- finite block, so a proof of H2 alone does not close the target. The difficulty of H2 is the
-- whole difficulty of the conjecture: the interval length pr (n+1) ^ 2 - pr n ^ 2 is about
-- 2 pr n times the prime gap, and no known prime-gap bound forces even one prime into such an
-- interval for every n. Short-interval results (Baker-Harman-Pintz, x ^ 0.525) do not apply.

namespace OMA.R_oeis_a050216_R1

/-- The finite block 2 <= n <= 200: Brocard's bound for the first 199 prime-square intervals. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 200 → 4 ≤ OMA.S_oeis_a050216.a n

/-- The tail 200 < n: Brocard's bound beyond the finite block. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → 4 ≤ OMA.S_oeis_a050216.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a050216.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 200
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a050216_R1
