import OMAStatements.S_oeis_a238736

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a238736.R1: the Pell quotient and the list below 32 of the balancing Wieferich primes

A238736 lists the primes `p` that divide their Pell quotient.  The entry states two things, the two
conjuncts of `main`:

* `H1`: for every prime `p`, `p` divides `P_{p - (2/p)}` — so the quotient is an integer — and the
  Pell-quotient definition is equivalent to `p^2` dividing the balancing number
  `B_{p - (8/p)}`.
* `H2`: below `32` the balancing Wieferich primes are exactly `13` and `31`.

`H1` gives the integrality together with the equivalence of the two definitions; `H2` is the
complete initial list.
-/

namespace OMA.R_oeis_a238736_R1

open OMA.S_oeis_a238736

/-- Step H1: the Pell divisibility and the equivalence of the two definitions -/
def H1 : Prop :=
  (∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ pell ((p : ℤ) - jacobiSym 2 p).toNat ∧ (IsBalancingWieferichPrime p ↔ (p : ℤ) ^ 2 ∣ balancing ((p : ℤ) - jacobiSym 8 p).toNat))

/-- Step H2: the complete list below 32: 13 and 31 -/
def H2 : Prop :=
  (∀ p : ℕ, p ≤ 31 → (IsBalancingWieferichPrime p ↔ p = 13 ∨ p = 31))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238736.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a238736_R1
