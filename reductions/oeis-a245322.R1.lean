import OMAStatements.S_oeis_a245322

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a245322.R1: Bala's parity and periodicity conjectures for the e.g.f. of A245322

A245322 has e.g.f. `Sum_{m >= 0} sin(m x)^m`.  Peter Bala's three conjectures are the three
conjuncts of `main`:

* `H1`: for `n >= 1`, `a(2n)` is even and `a(2n - 1)` is odd.
* `H2`: for every prime `p = 1 mod 4`, `a(n + (p - 1)) = a(n) mod p` for `n >= 1`.
* `H3`: for every prime `p = 3 mod 4`, `a(n + 2(p - 1)) = a(n) mod p` for `n >= 1`.

`H1` is the parity of the sequence; `H2` and `H3` are the two cases of Bala's periodicity statement,
with periods `p - 1` and `2(p - 1)` respectively.  The congruences are stated mod `p` as in the
entry.
-/

namespace OMA.R_oeis_a245322_R1

open OMA.S_oeis_a245322

/-- Step H1: a(2n) even and a(2n-1) odd for n >= 1 -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → Even (a (2 * n)) ∧ Odd (a (2 * n - 1)))

/-- Step H2: period p - 1 modulo p for primes p = 1 mod 4 -/
def H2 : Prop :=
  (∀ p n : ℕ, p.Prime → p % 4 = 1 → 1 ≤ n → a (n + (p - 1)) ≡ a n [ZMOD p])

/-- Step H3: period 2(p - 1) modulo p for primes p = 3 mod 4 -/
def H3 : Prop :=
  (∀ p n : ℕ, p.Prime → p % 4 = 3 → 1 ≤ n → a (n + 2 * (p - 1)) ≡ a n [ZMOD p])

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a245322.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a245322_R1
