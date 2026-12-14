import OMAStatements.S_oeis_a214123

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a214123.R1: the three claims on consecutive ones in A214123

A214123 is the least positive `k` with `n + k(n-1)` prime.  The entry's remark makes three claims,
the three conjuncts of `main`:

* `H1`: for `n >= 2`, if `2n - 1` is prime then `a(n) = 1`.
* `H2`: for every prime `p > 2`, `a((p + 1)/2) = 1`.
* `H3`: if infinitely many `p` have `p + 2` prime, then infinitely many `n >= 2` have
  `a(n) = 1` and `a(n + 1) = 1`.

`H1` is the direct criterion; `H2` is its restatement at the index `(p + 1)/2` of an odd prime and
`H3` is the consequence for consecutive ones, which keeps the twin prime conjecture as an explicit
hypothesis instead of assuming it.  All three are stated with the offset `2` of the sequence.
-/

namespace OMA.R_oeis_a214123_R1

open OMA.S_oeis_a214123

/-- Step H1: a(n) = 1 when 2n - 1 is prime, for n >= 2 -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → (2 * n - 1).Prime → a n = 1)

/-- Step H2: a((p + 1)/2) = 1 for every prime p > 2 -/
def H2 : Prop :=
  (∀ p : ℕ, p.Prime → 2 < p → a ((p + 1) / 2) = 1)

/-- Step H3: twin primes give infinitely many consecutive ones -/
def H3 : Prop :=
  ({p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite → {n : ℕ | 2 ≤ n ∧ a n = 1 ∧ a (n + 1) = 1}.Infinite)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a214123.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a214123_R1
