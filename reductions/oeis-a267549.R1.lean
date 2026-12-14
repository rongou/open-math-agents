import OMAStatements.S_oeis_a267549

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a267549.R1: the completeness of 3, 5, 7, 13, 23, 113 split into the two inclusions

A267549 lists the primes `prime k` with `floor((prime k / k)^2) ≤ prime (k+1) - prime k`, and the
entry conjectures that the list `3, 5, 7, 13, 23, 113` is complete, stated as
`{q | ∃ k ≥ 1, q = prime k ∧ prime k ^ 2 / k ^ 2 ≤ prime (k+1) - prime k} = {3, 5, 7, 13, 23, 113}`.

The two inclusions are different problems:

* `H1` (exhaustiveness): any prime meeting the gap inequality is one of the six. The inequality
  compares a gap between consecutive primes with `(prime k / k)^2 ≈ (log prime k)^2`; excluding all
  other `k` is the open half and needs information about prime gaps, not about six numbers.
* `H2` (the witnesses): each of `3, 5, 7, 13, 23, 113` is `prime k` for some `k ≥ 1` and satisfies
  the inequality — checked directly (`k = 2, 3, 4, 6, 9, 30`).

`main` is `Set.Subset.antisymm`.

-/

namespace OMA.R_oeis_a267549_R1

open OMA.S_oeis_a267549

/-- Every prime satisfying the gap inequality is in the list: the exhaustive half. -/
def H1 : Prop :=
  {q : ℕ | ∃ k : ℕ, 1 ≤ k ∧ q = prime k ∧ prime k ^ 2 / k ^ 2 ≤ prime (k + 1) - prime k} ⊆
    ({3, 5, 7, 13, 23, 113} : Set ℕ)

/-- Each of the six listed primes occurs at some index with the inequality: the finite verification. -/
def H2 : Prop :=
  ({3, 5, 7, 13, 23, 113} : Set ℕ) ⊆
    {q : ℕ | ∃ k : ℕ, 1 ≤ k ∧ q = prime k ∧ prime k ^ 2 / k ^ 2 ≤ prime (k + 1) - prime k}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267549.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a267549_R1
