import OMAStatements.S_oeis_a003075

/-!
# Second decomposition of A003075

`oeis-a003075` records four values of `minSize`, the minimal size of a sorting network:
`minSize 13 = 45`, `minSize 14 = 51`, `minSize 15 = 56` and `minSize 16 = 60`. The first
reduction groups the four values; this one splits along the direction of each bound. A lower
bound is a construction: exhibit a sorting network of that size, which is a finite object that can
be checked. An upper bound is the search obligation: no smaller network exists, which needs an
argument over all networks. Neither direction is implied by the other, and `minSize` is an
infimum, so both directions are needed to pin it down.
-/

namespace OMA.R_oeis_a003075_R2

open OMA.S_oeis_a003075

/-- The construction side: networks of the recorded sizes exist. -/
def H1 : Prop := 45 ≤ minSize 13 ∧ 51 ≤ minSize 14 ∧ 56 ≤ minSize 15 ∧ 60 ≤ minSize 16

/-- The search side: no smaller network exists. -/
def H2 : Prop := minSize 13 ≤ 45 ∧ minSize 14 ≤ 51 ∧ minSize 15 ≤ 56 ∧ minSize 16 ≤ 60

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a003075.main := by
  intro h1 h2
  obtain ⟨h1a, h1b, h1c, h1d⟩ := h1
  obtain ⟨h2a, h2b, h2c, h2d⟩ := h2
  exact ⟨le_antisymm h2a h1a, le_antisymm h2b h1b, le_antisymm h2c h1c, le_antisymm h2d h1d⟩

end OMA.R_oeis_a003075_R2
