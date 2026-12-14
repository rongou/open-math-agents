import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Endomorphism

/-! # Quotient stack is an algebraic space when G acts freely
Source: https://mathoverflow.net/questions/428676
Credit: @yhay81

As explained in the accepted comment, an algebraic stack is an algebraic space
if and only if its inertia groups are trivial, and for a quotient stack `[X/G]`
the inertia groups are the stabilizers of the `G`-action on `X`.
At the level of the action groupoid `[X/G]` (objects `x : X`, morphisms
`x ⟶ y` given by `{g : G // g • x = y}`), we prove:
1. For every `x : X`, the inertia (automorphism) group `Aut (ActionGroupoid.mk x)`
   is isomorphic to `MulAction.stabilizer G x`.
2. Every inertia group is trivial (`Subsingleton`) if and only if `G` acts
   freely on `X` (`∀ g x, g • x = x → g = 1`).
3. When `G` acts freely on `X`, the action groupoid `[X/G]` is equivalent as a
   category to the discrete category `Discrete (MulAction.orbitRel.Quotient G X)`
   of orbits.
-/
namespace OMA.S_mo_428676

open CategoryTheory

structure ActionGroupoid (G X : Type) [Group G] [MulAction G X] where
  obj : X

instance instCategoryActionGroupoid (G X : Type) [Group G] [MulAction G X] :
    Category (ActionGroupoid G X) where
  Hom x y := {g : G // g • x.obj = y.obj}
  id x := ⟨1, one_smul G x.obj⟩
  comp f g := ⟨g.1 * f.1, by rw [mul_smul, f.2, g.2]⟩
  id_comp f := Subtype.ext (mul_one f.1)
  comp_id f := Subtype.ext (one_mul f.1)
  assoc f g h := Subtype.ext (mul_assoc h.1 g.1 f.1).symm

theorem main :
    ∀ (G X : Type) [Group G] [MulAction G X],
      (∀ x : X, Nonempty (Aut (ActionGroupoid.mk (G := G) x) ≃* MulAction.stabilizer G x)) ∧
      ((∀ x : X, Subsingleton (Aut (ActionGroupoid.mk (G := G) x))) ↔
        ∀ (g : G) (x : X), g • x = x → g = 1) ∧
      ((∀ (g : G) (x : X), g • x = x → g = 1) →
        Nonempty (ActionGroupoid G X ≌ Discrete (MulAction.orbitRel.Quotient G X))) := by
  sorry

end OMA.S_mo_428676
