import Mathlib

/-!
# Categorical description of strict surjections

Source: https://mathoverflow.net/questions/492863

The question asks for a purely categorical description of the equivariant maps whose
fibers all contain at least two elements, applicable in particular to any locally
cartesian closed category. The criterion is that whenever a pullback of the map along
(p : Z 	o Y) is monic over (Z), the object (Z) is initial.

Formalization notes:
* `Action (Type u) G` is the category of (G)-sets and equivariant functions.
* Two distinct preimages express the fiber condition without assuming finite fibers.
* `pullback.snd f p` is the base change of `f` to `Z`. The criterion uses only
  pullbacks, monomorphisms, and the universal property of an initial object.
  These notions make sense in any locally cartesian closed category.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_492863

universe u v

/-- Every base change that is a monomorphism is over an initial object. -/
def CategoricalStrict {C : Type u} [Category.{v} C] [HasPullbacks C]
    {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ (Z : C) (p : Z ⟶ Y), Mono (pullback.snd f p) → Nonempty (IsInitial Z)

theorem main : ∀ (G : Type u) [Group G] (X Y : Action (Type u) G) (f : X ⟶ Y),
    (∀ y : Y.V, ∃ x₁ x₂ : X.V, x₁ ≠ x₂ ∧ f.hom x₁ = y ∧ f.hom x₂ = y) ↔
      CategoricalStrict f := by
  sorry

end OMA.S_mo_492863
