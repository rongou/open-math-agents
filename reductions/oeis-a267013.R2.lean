import OMAStatements.S_oeis_a267013

/-!
# Second decomposition of A267013

`oeis-a267013` records three values of `primeTypeCount`, the number of distinct digital types
among the primes with exactly `n` digits, for `n = 14, 15, 16`. The first reduction lists the
three claims; this one splits along the direction of each bound. Reaching a count is a statement
about the primes that do occur, which are witnessed individually. Not exceeding it is the search
obligation that no further digital type appears. Neither direction is implied by the other.
-/

namespace OMA.R_oeis_a267013_R2

open OMA.S_oeis_a267013

/-- The witness side: at least the recorded number of digital types occurs. -/
def H1 : Prop :=
  190402538 ≤ primeTypeCount 14 ∧ 1378294708 ≤ primeTypeCount 15 ∧
    10437142874 ≤ primeTypeCount 16

/-- The search side: no further digital type occurs. -/
def H2 : Prop :=
  primeTypeCount 14 ≤ 190402538 ∧ primeTypeCount 15 ≤ 1378294708 ∧
    primeTypeCount 16 ≤ 10437142874

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267013.main := by
  intro h1 h2
  obtain ⟨h1a, h1b, h1c⟩ := h1
  obtain ⟨h2a, h2b, h2c⟩ := h2
  exact ⟨le_antisymm h2a h1a, le_antisymm h2b h1b, le_antisymm h2c h1c⟩

end OMA.R_oeis_a267013_R2
