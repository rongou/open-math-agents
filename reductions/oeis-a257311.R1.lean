import OMAStatements.S_oeis_a257311

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a257311.R1: the EKG sequence on prime+2 split into primes, distinctness and range

A257311: `a(1) = 4`, `a(2) = 5`, and each later term is the smallest number of the form
`prime + 2` not used before that shares a factor with the previous term. Shevelev conjectured that
`a n - 2` runs through the primes, stated as
`Set.BijOn (fun n => a n - 2) {n | 1 ≤ n} {p | p.Prime}`.

The three components:

* `H1` (codomain): `a n - 2` is prime for `n ≥ 1`. The greedy rule only ever picks admissible
  numbers, but the subtraction and the junk value at `n = 0` have to be controlled.
* `H2` (distinctness): the rule forbids repeats, so equal values force equal indices.
* `H3` (range): every prime `p` occurs (as `p + 2`). The step from the previous term to the next is
  only constrained by a common factor, and no argument is known that reaches every prime; this is
  the open core, and it is where Shevelev's remark on Dirichlet's theorem is used to keep the
  sequence defined.

`main` repacks the definition of `Set.BijOn`.

-/

namespace OMA.R_oeis_a257311_R1

open OMA.S_oeis_a257311

/-- `a n - 2` is prime for every `n ≥ 1`. -/
def H1 : Prop :=
  Set.MapsTo (fun n : ℕ => a n - 2) {n : ℕ | 1 ≤ n} {p : ℕ | p.Prime}

/-- Distinct indices give distinct primes: no prime is used twice. -/
def H2 : Prop :=
  Set.InjOn (fun n : ℕ => a n - 2) {n : ℕ | 1 ≤ n}

/-- Every prime occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn (fun n : ℕ => a n - 2) {n : ℕ | 1 ≤ n} {p : ℕ | p.Prime}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a257311.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a257311_R1
