import OMAStatements.S_oeis_a158787

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a158787.R1: the square-sum sequence split into support, distinctness and range

A076991: `1, 2`, then the smallest unused positive integer whose sum with the two preceding terms
is a square. The conjecture is that it is a permutation of the positive integers, stated with the
sequence named `c` as `Set.BijOn c {n | 1 ≤ n} {m | 1 ≤ m}`. (A158787 itself is the inverse map, so
the permutation claim is what makes it total.)

Three separate pieces:

* `H1` (codomain): every term is positive — the `if n = 0 then 0` placeholder must not leak into
  the offset.
* `H2` (distinctness): the greedy rule takes an unused number, so equal terms force equal indices.
* `H3` (range): every positive integer occurs. The rule only asks for a square sum and there is no
  known bound on the terms skipped, so this is the open core.

`main` repacks the components of `Set.BijOn`.

-/

namespace OMA.R_oeis_a158787_R1

open OMA.S_oeis_a158787

/-- Every term of the sequence is a positive integer. -/
def H1 : Prop :=
  Set.MapsTo c {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No integer occurs at two different positive indices. -/
def H2 : Prop :=
  Set.InjOn c {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn c {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a158787.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a158787_R1
