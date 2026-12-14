import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Complement to a point stabilizer characterizes sharply transitive subgroup actions

Source: https://mathoverflow.net/questions/377119 (comment 6 on the question).
In discussing criteria for an algebraic variety to admit a group structure, comment 6 proposes
testing whether the full automorphism group `A` contains a subgroup `G` complementing the
stabilizer `A_x` of a point `x`, in the sense that multiplication `G × A_x → A` is a bijection.
We formalize the exact group-action equivalence for any group `A` (`Group A`) acting transitively
on a type `X` (`MulAction A X`, `MulAction.IsPretransitive A X`), basepoint `x : X`, and
subgroup `G : Subgroup A`: the multiplication map
`(fun p : G × MulAction.stabilizer A x => (p.1 : A) * (p.2 : A))` is bijective if and only if
the restricted action of `G` on `X` is sharply transitive at `x`
(`∀ y : X, ∃! g : G, (g : A) • x = y`).
Credit: @yhay81

Not stated here: effective algebro-geometric criteria or procedures for discovering algebraic
group structures on a given variety `X` over a field `k`.
-/

namespace OMA.S_mo_377119

theorem main :
    ∀ (A X : Type) [Group A] [MulAction A X] [MulAction.IsPretransitive A X]
      (x : X) (G : Subgroup A),
      Function.Bijective (fun p : G × MulAction.stabilizer A x => (p.1 : A) * (p.2 : A)) ↔
      (∀ y : X, ∃! g : G, (g : A) • x = y) := by
  sorry

end OMA.S_mo_377119
