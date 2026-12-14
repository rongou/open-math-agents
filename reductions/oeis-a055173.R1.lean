import OMAStatements.S_oeis_a055173

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a055173.R1: the permutation claim split into codomain, distinctness and range

A055173 is the list of distinct terms of the segment sequence A055171/A055187, in order of first
occurrence, and the conjecture is that it is a permutation of the positive integers, stated as
`Set.BijOn a (Set.Ici 1) (Set.Ici 1)`.

`Set.BijOn` is by definition three claims, and they are three different pieces of mathematics:

* `H1` (codomain): every term is a positive integer. Here it is almost a matter of reading the
  definition (a term is an entry of a stage, and stages hold positive integers), so this is the
  cheap side; it fails only if the `sInf`/`getD` junk value can surface.
* `H2` (distinctness): two different indices never give the same integer. Since a first-occurrence
  list has distinct entries, this reduces to proving that the same integer cannot be picked at two
  different stages, i.e. that a stage only grows the list of distinct terms.
* `H3` (range): every positive integer occurs. This is the whole conjecture: the mechanism that
  makes 1, 2, 3, ... appear is the growth of the number-of-times counters, and nothing so far
  bounds the integers produced.

No hypothesis mentions the target, another hypothesis, or `main`; `main` only repacks the three
components, since the target unfolds to exactly their conjunction.

-/

namespace OMA.R_oeis_a055173_R1

open OMA.S_oeis_a055173

/-- Every term is at least 1: `a` lands in the positive integers. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) (Set.Ici 1)

/-- Two positive indices with the same value are equal: no integer is listed twice. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every positive integer occurs as a term. This is the open core of the conjecture. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a055173.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a055173_R1
