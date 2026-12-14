import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Injectivity of the action-diagonal map and triviality of point stabilizers

Source: https://mathoverflow.net/questions/479589 (comment by Keerthi Madapusi).
In discussing when the diagonal of a quotient/classifying stack is a monomorphism, the
comment observes that for a group `G`, the diagonal of `BG` is a monomorphism if and only if
`G` is trivial. At the level of group actions on sets (the action groupoid `G × X ⇉ X`), the
action-diagonal map `Φ : G × X → X × X`, `(g, x) ↦ (g • x, x)`, is injective if and only if
every point stabilizer is trivial (`∀ g x, g • x = x → g = 1`); in particular, for the
trivial action on a one-point type `PUnit`, `Φ` is injective if and only if `G` is trivial
(`Subsingleton G`).
Credit: @yhay81

Not stated here: the main question on étale representable morphisms of derived algebraic
stacks and their diagonals.
-/

namespace OMA.S_mo_479589

theorem main :
    (∀ (G X : Type) [Group G] [MulAction G X],
      Function.Injective (fun p : G × X => (p.1 • p.2, p.2)) ↔
      ∀ (g : G) (x : X), g • x = x → g = 1) ∧
    (∀ (G : Type) [Group G],
      Function.Injective (fun p : G × PUnit => (p.2, p.2)) ↔ Subsingleton G) := by
  sorry

end OMA.S_mo_479589
