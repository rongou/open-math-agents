import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Groupoid
import Mathlib.GroupTheory.GroupAction.Basic

/-! # Universal property of the action groupoid [X/G] and equivalence with X/G iff free
Source: https://mathoverflow.net/questions/358630

The question asks why we study the stack quotient `[X/G]` rather than the
categorical quotient `X/G`, and whether the two notions agree if and only if
the `G`-action on `X` is free.

We model `[X/G]` as the action groupoid `ActionGpd G X` (objects `x : X`,
morphisms `x ⟶ y` given by `{ g : G // g • x = y }`) and `X/G` as the discrete
groupoid `Discrete (Quotient (MulAction.orbitRel G X))`, and prove both:
(1) Universal property: functors `ActionGpd G X ⥤ D` are in bijection with
    `G`-equivariant descent data `(f : X → D, α : ∀ g x, f x ⟶ f (g • x))`
    satisfying the cocycle conditions;
(2) The canonical quotient functor `quotFunctor : ActionGpd G X ⥤ Discrete (X/G)`
    is an equivalence of categories if and only if `G` acts freely on `X`
    (`∀ g x, g • x = x → g = 1`).

Credit: @yhay81
-/

namespace OMA.S_mo_358630

open CategoryTheory

/-- The action groupoid `[X/G]` for a group `G` acting on a type `X`. -/
structure ActionGpd (G X : Type) [Group G] [MulAction G X] where
  val : X

instance (G X : Type) [Group G] [MulAction G X] : Groupoid (ActionGpd G X) where
  Hom a b := { g : G // g • a.val = b.val }
  id a := ⟨1, one_smul G a.val⟩
  comp f₁ f₂ := ⟨f₂.1 * f₁.1, by rw [mul_smul, f₁.2, f₂.2]⟩
  id_comp f := Subtype.ext (mul_one f.1)
  comp_id f := Subtype.ext (one_mul f.1)
  assoc f₁ f₂ f₃ := Subtype.ext (mul_assoc f₃.1 f₂.1 f₁.1).symm
  inv := fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  inv_comp := fun ⟨g, _⟩ => Subtype.ext (mul_inv_cancel g)
  comp_inv := fun ⟨g, _⟩ => Subtype.ext (inv_mul_cancel g)

/-- A `G`-equivariant cocycle (descent datum) from `X` into a category `D`. -/
structure EquivData (G X D : Type) [Group G] [MulAction G X] [Category D] where
  obj : X → D
  act : ∀ (g : G) (x : X), obj x ⟶ obj (g • x)
  act_one : ∀ x : X, act 1 x = eqToHom (congrArg obj (one_smul G x).symm)
  act_mul : ∀ (g₂ g₁ : G) (x : X),
    act (g₂ * g₁) x =
      act g₁ x ≫ act g₂ (g₁ • x) ≫ eqToHom (congrArg obj (mul_smul g₂ g₁ x).symm)

/-- The canonical quotient functor `[X/G] ⥤ Discrete (X/G)`. -/
def quotFunctor (G X : Type) [Group G] [MulAction G X] :
    ActionGpd G X ⥤ Discrete (Quotient (MulAction.orbitRel G X)) where
  obj a := Discrete.mk (Quotient.mk (MulAction.orbitRel G X) a.val)
  map := fun {a b} ⟨g, hg⟩ =>
    Discrete.eqToHom (Quotient.sound ⟨g⁻¹, by dsimp only; rw [← hg, inv_smul_smul]⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem main :
    (∀ (G X D : Type) [Group G] [MulAction G X] [Category D],
      Nonempty ((ActionGpd G X ⥤ D) ≃ EquivData G X D)) ∧
    (∀ (G X : Type) [Group G] [MulAction G X],
      (quotFunctor G X).IsEquivalence ↔ ∀ (g : G) (x : X), g • x = x → g = 1) := by
  sorry

end OMA.S_mo_358630
