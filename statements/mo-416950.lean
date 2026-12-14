import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Equivalence

/-!
# Contravariance of slice fibrations and self-duality of groupoids

Source: https://mathoverflow.net/questions/416950
Credit: @yhay81

The question asks two questions about constructing the bivariant mapping space
functor from the twisted arrow category `Tw(C) → C × Cᵒᵖ`:
1. Whether the right fibration `C_{/x} ≃ Tw(C)_x → C` is classified by a
   contravariant functor `Cᵒᵖ → Spaces` (representing `Hom(-, x)`), rather
   than a covariant functor `C → Spaces`.
2. Why taking the opposite of a mapping space (groupoid / ∞-groupoid) yields
   an equivalent space (`Kᵒᵖ ≃ K`).

We formalize both points at the 1-categorical level:
1. For any category `C` and object `x : C`, the forgetful functor
   `Over.forget x : Over x ⥤ C` has unique lifts along every morphism
   `f : y ⟶ u.left` in `C` (making it a discrete fibration classified by
   a contravariant functor `F : Cᵒᵖ ⥤ Type` naturally isomorphic to
   `y ↦ (y.unop ⟶ x)` via precomposition).
2. For any groupoid `G`, there is a canonical equivalence of categories
   `e : G ≌ Gᵒᵖ` acting on objects as `a ↦ op a` and on morphisms as
   `f ↦ (Groupoid.inv f).op`.
-/

open CategoryTheory

namespace OMA.S_mo_416950

theorem main :
    (∀ (C : Type) [Category C] (x : C) (u : Over x) (y : C) (f : y ⟶ u.left),
      ∃! p : Σ (v : Over x), {φ : v ⟶ u // ∃ h : v.left = y, φ.left = eqToHom h ≫ f},
        True) ∧
    (∀ (C : Type) [SmallCategory C] (x : C),
      ∃ (F : Cᵒᵖ ⥤ Type) (φ : ∀ y : Cᵒᵖ, F.obj y ≃ (y.unop ⟶ x)),
        ∀ {y z : Cᵒᵖ} (f : y ⟶ z) (g : F.obj y),
          φ z (F.map f g) = f.unop ≫ φ y g) ∧
    (∀ (G : Type) [Groupoid G],
      ∃ (e : G ≌ Gᵒᵖ) (hobj : ∀ a : G, e.functor.obj a = Opposite.op a),
        ∀ {a b : G} (f : a ⟶ b),
          eqToHom (hobj a).symm ≫ e.functor.map f ≫ eqToHom (hobj b) =
            (Groupoid.inv f).op) := by
  sorry

end OMA.S_mo_416950
