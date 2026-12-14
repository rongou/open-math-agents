import OMAStatements.S_oeis_a375178

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a375178.R1: Bala's two supercongruences for A375178

A375178 is `a(n) = Sum_{k < n} C(n+k-1, k)^3`.  Peter Bala's two conjectures are the two
conjuncts of `main`:

* `H1`: `a(p) = 1 mod p^5` for every prime `p >= 7`.
* `H2`: `a(p^r) = a(p^(r-1)) mod p^(3r+3)` for every prime `p >= 5` and `r >= 2`.

`H1` is the single-prime supercongruence; `H2` is its iterated form at prime powers.  Both are
stated in `ℤ` as divisibility of the differences.
-/

namespace OMA.R_oeis_a375178_R1

open OMA.S_oeis_a375178

/-- Step H1: a(p) = 1 mod p^5 for primes p >= 7 -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → 7 ≤ p → (p : ℤ) ^ 5 ∣ a p - 1)

/-- Step H2: the prime-power supercongruence mod p^(3r+3) -/
def H2 : Prop :=
  ∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → (p : ℤ) ^ (3 * r + 3) ∣ a (p ^ r) - a (p ^ (r - 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375178.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a375178_R1
