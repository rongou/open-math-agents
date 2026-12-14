import OMAStatements.S_oeis_a362889

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a362889.R1: Sycamore's sequence split into support, distinctness and range

A362889: `a(n) = n` for `n ≤ 2`, and later each term is the least novel multiple of the product of
the primes below `gpf(i*j)` missing from `i*j` (or of the least prime above `gpf(i*j)` when that
product is 1). Sycamore conjectures a permutation of the positive integers,
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.

The three components of the definition:

* `H1` (codomain): every term is positive. The `sInf` and `if n = 0` placeholders sit next to the
  definition, so this is the statement that they never become the value.
* `H2` (distinctness): least *novel* multiple means the rule avoids earlier terms, so a repeat can
  only come from the junk value.
* `H3` (range): every positive integer is a multiple of the chosen base for some step. Which bases
  `missingProd` produces is sensitive to the last two terms, and no argument is known that reaches
  every integer; this is the open core.

`main` repacks `Set.BijOn`.

-/

namespace OMA.R_oeis_a362889_R1

open OMA.S_oeis_a362889

/-- Every term is a positive integer. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- The sequence takes each value at most once. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a362889.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a362889_R1
