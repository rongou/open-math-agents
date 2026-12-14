import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Orbits of a group action partition the underlying set into pairwise disjoint subsets

Source: https://mathoverflow.net/questions/412755 (first comment on the question).
Credit: @yhay81

The first comment on the question points out that the orbits of a fixed group action are
pairwise disjoint and partition the space into their disjoint union.

We formalize this for any group `G` acting on a type `X` (`[Group G] [MulAction G X]`):
1. Every point `x : X` belongs to its orbit `MulAction.orbit G x` (so `⋃ x, orbit G x = Set.univ`);
2. Any two orbits are either equal or disjoint:
   `MulAction.orbit G x = MulAction.orbit G y ∨ Disjoint (MulAction.orbit G x) (MulAction.orbit G y)`;
3. Distinct orbits are disjoint (`MulAction.orbit G x ≠ MulAction.orbit G y → Disjoint ...`).

Not stated here: Borel orbits on flag varieties `G/P` or sections of line bundles `ℒ_λ` on
intersections of big cells.
-/

namespace OMA.S_mo_412755

/-- For any group action `MulAction G X`, the orbits `MulAction.orbit G x` cover `X` and
any two orbits are either equal or disjoint. -/
theorem main :
    ∀ {G X : Type} [Group G] [MulAction G X],
      (∀ x : X, x ∈ MulAction.orbit G x) ∧
      (⋃ x : X, MulAction.orbit G x) = Set.univ ∧
      (∀ x y : X,
        MulAction.orbit G x = MulAction.orbit G y ∨
        Disjoint (MulAction.orbit G x) (MulAction.orbit G y)) := by
  sorry

end OMA.S_mo_412755
