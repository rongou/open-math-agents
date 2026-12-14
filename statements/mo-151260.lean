import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Every non-abelian group admits a proper non-trivial subgroup

Source: https://mathoverflow.net/questions/151260 (comment on the question).

In discussing intermediate subfactors of group subfactors, a comment remarks that a non-abelian
simple group `G` admits no proper non-trivial normal subgroups, yet it always admits a proper
non-trivial subgroup.

This formalization states the general fact: every non-abelian group `G` (satisfying
`¬ ∀ x y : G, x * y = y * x`) has a subgroup `H : Subgroup G` with `H ≠ ⊥` and `H ≠ ⊤`.

Credit: @yhay81

Not stated here: the main question on planar algebraic translation of property C for subfactors.
-/

namespace OMA.S_mo_151260

/-- Every non-abelian group admits a proper non-trivial subgroup. -/
theorem main :
    ∀ {G : Type} [Group G],
      (¬ ∀ x y : G, x * y = y * x) → ∃ H : Subgroup G, H ≠ ⊥ ∧ H ≠ ⊤ := by
  sorry

end OMA.S_mo_151260
