import Mathlib

/-!
# A353794: a multiple-free pair of multiplicative functions

Source: https://oeis.org/A353794
Credit: @MechaVanguard

`A353794(n) = A353791(sigma(A003961(n)))` where `A353791(n) = A003958(n) * A064989(n)`, all of
them multiplicative functions read off from the prime factorisation:

* `A003958(p ^ e) = (p - 1) ^ e`,
* `A064989(p ^ e) = (previous prime) ^ e`,
* `A003961(p ^ e) = (next prime) ^ e`.

`A353793` is multiplicative with `A353793(p ^ e) = ((q - 1) * p) ^ e`, where `q` is the least
prime larger than `p`.

The OEIS entry records the conjecture that `A353794(n)` is not a multiple of `A353793(n)` for any
`n` other than `1`.  Mathlib has neither `nextPrime` nor `prevPrime`, so both are defined here;
`prevPrime 2` is taken to be `1`, matching `A064989(2 ^ e) = 1`.
-/

namespace OMA.S_oeis_a353794

/-- The least prime greater than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q : ℕ | Nat.Prime q ∧ p < q}

/-- The greatest prime smaller than `p`, with value `1` when there is none. -/
def prevPrime (p : ℕ) : ℕ := max 1 (Nat.findGreatest (fun q : ℕ => Nat.Prime q ∧ q < p) p)

/-- A003958: multiplicative, `p ^ e` maps to `(p - 1) ^ e`. -/
def a003958 (n : ℕ) : ℕ := n.factorization.prod fun p e => (p - 1) ^ e

/-- A064989: multiplicative, `p ^ e` maps to `(previous prime) ^ e`. -/
def a064989 (n : ℕ) : ℕ := n.factorization.prod fun p e => prevPrime p ^ e

/-- A003961: multiplicative, `p ^ e` maps to `(next prime) ^ e`. -/
noncomputable def a003961 (n : ℕ) : ℕ := n.factorization.prod fun p e => nextPrime p ^ e

/-- A353791: `A003958(n) * A064989(n)`. -/
def a353791 (n : ℕ) : ℕ := a003958 n * a064989 n

/-- A353793: multiplicative, `p ^ e` maps to `((q - 1) * p) ^ e` with `q` the least prime above `p`. -/
noncomputable def a353793 (n : ℕ) : ℕ := n.factorization.prod fun p e => ((nextPrime p - 1) * p) ^ e

/-- A353794: `A353791` applied to the sum of the divisors of `A003961(n)`. -/
noncomputable def a353794 (n : ℕ) : ℕ := a353791 ((a003961 n).divisors.sum id)

theorem main : ∀ n : ℕ, n ≠ 1 → ¬ (a353793 n) ∣ (a353794 n) := by
  sorry

end OMA.S_oeis_a353794
