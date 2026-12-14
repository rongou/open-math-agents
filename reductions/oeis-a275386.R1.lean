import OMAStatements.S_oeis_a275386

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a275386.R1: the concatenation sequence split into the odd-digit condition, distinctness and range

A275386: `a(1) = 1`, and each later term is the smallest positive integer not used before for which
the concatenation of `|a(n) - a(n+1)|` and `a(n+1)` is prime. Angelini and Falcoz conjecture that
the sequence is a permutation of the odd integers not ending in 5, stated as
`Set.BijOn a {n | 1 ≤ n} {n | n % 2 = 1 ∧ n % 10 ≠ 5}`.

Three separate claims:

* `H1` (codomain): every term is odd and does not end in 5. This is arithmetic on the concatenation
  rule: a term ending in 5 or an even term makes the concatenated number composite, so the greedy
  choice cannot take it.
* `H2` (distinctness): the rule requires the term to be unused, so a repeat is only possible through
  the junk value of `sInf`.
* `H3` (range): every odd integer not ending in 5 occurs. The rule allows the difference to be huge,
  and there is no bound on the gaps; this is the open core.

`main` repacks `Set.BijOn`.

-/

namespace OMA.R_oeis_a275386_R1

open OMA.S_oeis_a275386

/-- Every term is odd and does not end with the digit 5. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {n : ℕ | n % 2 = 1 ∧ n % 10 ≠ 5}

/-- No value is taken twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every odd number not ending in 5 occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {n : ℕ | n % 2 = 1 ∧ n % 10 ≠ 5}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a275386.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a275386_R1
