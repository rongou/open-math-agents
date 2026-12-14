import OMAStatements.S_oeis_a259542

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a259542.R1: the permutation claim split into oddness, distinctness and range

A259542: `a(1) = 1` and each later term is the smallest unused positive integer whose mean with the
previous term is triangular. The conjecture is that the sequence is a permutation of the odd numbers,
`Set.BijOn a (Set.Ici 1) {m | Odd m}`.

The three components of `Set.BijOn` are genuinely separate here:

* `H1` (codomain): every term is odd. This is arithmetic about the greedy rule, not bookkeeping: the
  previous term is odd, so the sum has to be even, and a triangular number `k(k+1)/2` with an even
  sum forces `k ≡ 0, 3 (mod 4)`; the least unused candidate must then be odd.
* `H2` (distinctness): the rule takes an unused integer at each step, so this is the statement that
  a term is never repeated through the `sInf` junk value.
* `H3` (range): every odd positive integer eventually appears. Nothing in the greedy rule bounds
  which odd numbers are produced; this is the open part.

`main` repacks the three components of the definition.

-/

namespace OMA.R_oeis_a259542_R1

open OMA.S_oeis_a259542

/-- Every term is odd: the codomain half of the permutation claim. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) {m : ℕ | Odd m}

/-- No odd number occurs twice: indices of equal terms coincide. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every odd positive integer is a term. The open core. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) {m : ℕ | Odd m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a259542.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a259542_R1
