import OMAStatements.S_oeis_a224887

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a224887.R1: the three Honaker trios split into the two inclusions

A Honaker trio is a triple of consecutive primes `p < q < r` with `p ∣ qr + 1`; the known ones are
`(2, 3, 5)`, `(3, 5, 7)`, `(61, 67, 71)`, and the entry conjectures (keywords fini, full) that there
are no others, stated as `{p | p.Prime ∧ p ∣ nextPrime p * nextPrime (nextPrime p) + 1} = {2, 3, 61}`.

The equality of sets is two independent claims:

* `H1` (no others): every prime `p` with `p ∣ qr + 1` is one of `2, 3, 61`. This is the exhaustive
  half, where Caldwell and Cheng's computation below `2*10^17` and their Cramér-Granville
  conditional argument live; it says nothing about small cases.
* `H2` (the three witnesses): `2, 3, 61` really do satisfy the divisibility: `2 ∣ 3*5+1 = 16`,
  `3 ∣ 5*7+1 = 36`, `61 ∣ 67*71+1 = 4758`. Purely finite arithmetic once `nextPrime` is evaluated
  at these values.

`main` is `Set.Subset.antisymm`.

-/

namespace OMA.R_oeis_a224887_R1

open OMA.S_oeis_a224887

/-- No Honaker trio is missing from the list: the exhaustive half. -/
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ p ∣ nextPrime p * nextPrime (nextPrime p) + 1} ⊆ ({2, 3, 61} : Set ℕ)

/-- The three listed primes are Honaker trios: the finite verification. -/
def H2 : Prop :=
  ({2, 3, 61} : Set ℕ) ⊆ {p : ℕ | p.Prime ∧ p ∣ nextPrime p * nextPrime (nextPrime p) + 1}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224887.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a224887_R1
