import Mathlib.RepresentationTheory.Character
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Complex.Basic

/-!
# The character of a representation is determined by its restriction to cyclic subgroups

Source: https://mathoverflow.net/questions/104268 (comment on the question).

In discussing how to compute the Galois-group decomposition of cohomology for non-cyclic covers
of `ℙ¹`, a comment remarks that the character of a representation is determined by its
restriction to its cyclic subgroups.

This formalization states that for any group `G` and any two finite-dimensional complex
representations `V, W : FDRep ℂ G`, if `V.character` and `W.character` agree on every cyclic
subgroup of `G` (equivalently, the restricted representations `V` and `W` to every cyclic
subgroup have equal characters), then `V.character = W.character`.

Credit: @yhay81

Not stated here: the main question on explicit Chevalley–Weil formulas for eigenspace dimensions
in cohomology of non-cyclic branched covers of `ℙ¹`.
-/

namespace OMA.S_mo_104268

/-- For any group `G` and any two finite-dimensional complex representations `V, W : FDRep ℂ G`,
if their characters agree on every cyclic subgroup of `G`, then `V.character = W.character`. -/
theorem main :
    ∀ {G : Type} [Group G] (V W : FDRep ℂ G),
      (∀ H : Subgroup G, IsCyclic H → ∀ h ∈ H, V.character h = W.character h) →
      V.character = W.character := by
  sorry

end OMA.S_mo_104268
