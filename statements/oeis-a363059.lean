import Mathlib

/-!
# A363059: numbers `k` with as many divisors of `k ^ 2` as of `phi k`

Source: https://oeis.org/A363059
Credit: @MechaVanguard

The sequence lists the positive integers `k` such that the number of divisors of `k ^ 2`
equals the number of divisors of Euler's totient of `k`.  The OEIS entry reports that
Amroune, Bellaouar and Boudaoud (2023) characterise the solutions of this equation and
prove that **Dickson's conjecture implies that the sequence is infinite**; whether it is
infinite is therefore the open problem recorded by the entry.

This statement says exactly that: the solution set is infinite.  Both functions are the
standard ones: `Nat.divisors` for the divisor set and `Nat.totient` for Euler's totient.
-/

namespace OMA.S_oeis_a363059

/-- The set of solutions of `d k ^ 2 = d (phi k)`, restricted to positive `k`. -/
def Solutions : Set ℕ :=
  {k : ℕ | 0 < k ∧ (k ^ 2).divisors.card = (Nat.totient k).divisors.card}

/-- A363059: the OEIS entry reports that Dickson's conjecture implies that the sequence of
positive `k` with `d k ^ 2 = d (phi k)` is infinite; whether it is infinite is open. -/
theorem main : Solutions.Infinite := by
  sorry

end OMA.S_oeis_a363059
