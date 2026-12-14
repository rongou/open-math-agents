import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Factorization of the diagonal via the relative diagonal and pullback of Δ_Y

Source: https://mathoverflow.net/questions/172386
Credit: @yhay81

The question asks whether a stack `X` that is representable finite étale over
an algebraic stack `Y` (whose diagonal `Δ_Y : Y → Y × Y` is representable by
schemes) also has a representable diagonal `Δ_X : X → X × X`. As pointed out
in Jason Starr's comment, `Δ_X` factors as the composition of the relative
diagonal `Δ_{X/Y} : X → X ×_Y X` followed by the canonical morphism
`X ×_Y X → X × X`, and the latter is the pullback of `Δ_Y : Y → Y × Y` along
`f × f : X × X → Y × Y`. Hence any property of morphisms stable under pullback
and composition (such as representability by schemes) that holds for `Δ_Y` and
`Δ_{X/Y}` automatically holds for `Δ_X`.

We formalize this factorization, Cartesian square (`IsPullback`), and
inheritance for any morphism property `P` stable under pullback and
composition in any category with binary products and pullbacks.
-/

open CategoryTheory Limits

namespace OMA.S_mo_172386

/-- The absolute diagonal `Δ_X : X ⟶ X ⨯ X`. -/
noncomputable def absDiag {C : Type} [Category C] [HasBinaryProducts C] (X : C) :
    X ⟶ X ⨯ X :=
  prod.lift (𝟙 X) (𝟙 X)

/-- The relative diagonal `Δ_{X/Y} : X ⟶ pullback f f`. -/
noncomputable def relDiag {C : Type} [Category C] [HasPullbacks C]
    {X Y : C} (f : X ⟶ Y) : X ⟶ pullback f f :=
  pullback.lift (𝟙 X) (𝟙 X) rfl

/-- The canonical morphism `pullback f f ⟶ X ⨯ X`. -/
noncomputable def pbToProd {C : Type} [Category C] [HasBinaryProducts C] [HasPullbacks C]
    {X Y : C} (f : X ⟶ Y) : pullback f f ⟶ X ⨯ X :=
  prod.lift (pullback.fst f f) (pullback.snd f f)

theorem main :
    ∀ (C : Type) [Category C] [HasBinaryProducts C] [HasPullbacks C]
      (X Y : C) (f : X ⟶ Y),
      (relDiag f ≫ pbToProd f = absDiag X) ∧
      IsPullback (pbToProd f) (pullback.fst f f ≫ f) (prod.map f f) (absDiag Y) ∧
      (∀ (P : ∀ {A B : C}, (A ⟶ B) → Prop),
        (∀ {A B D : C} (u : A ⟶ B) (v : B ⟶ D), P u → P v → P (u ≫ v)) →
        (∀ {A B D E : C} {fst : A ⟶ B} {snd : A ⟶ D} {u : B ⟶ E} {v : D ⟶ E},
          IsPullback fst snd u v → P v → P fst) →
        P (absDiag Y) → P (relDiag f) → P (absDiag X)) := by
  sorry

end OMA.S_mo_172386
