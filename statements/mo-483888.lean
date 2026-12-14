import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Order.Atoms
import Mathlib.Data.Finite.Defs

/-!
# Centralizers of non-central elements in a finite group lie in maximal subgroups

Source: https://mathoverflow.net/questions/483888 (comment on the question).

In discussing the classification of centralizers of elements in finite simple groups of Lie type
(such as the Ree groups `²G₂(3^{2n+1})`), a comment notes that every centralizer of a non-central
element is contained in a maximal subgroup.

This formalization states that in any finite group `G`, for every non-central element `g : G`
(`g ∉ Subgroup.center G`), the centralizer `Subgroup.centralizer {g}` is contained in some
maximal proper subgroup `M` (`IsCoatom M`).

Credit: @yhay81

Not stated here: the main question requesting a reference for the classification of element
centralizers in the Ree groups `²G₂(3^{2n+1})`.
-/

namespace OMA.S_mo_483888

/-- In any finite group `G`, the centralizer of any non-central element `g ∉ Subgroup.center G`
is contained in a maximal proper subgroup `M` (`IsCoatom M`). -/
theorem main :
    ∀ {G : Type} [Group G] [Finite G] (g : G),
      g ∉ Subgroup.center G →
      ∃ M : Subgroup G, IsCoatom M ∧ Subgroup.centralizer ({g} : Set G) ≤ M := by
  sorry

end OMA.S_mo_483888
