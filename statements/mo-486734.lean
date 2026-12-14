import Mathlib.CategoryTheory.Monoidal.Category

/-! # Lax monoidal structure on Hom(𝟙_ C, -) in a monoidal category
Source: https://mathoverflow.net/questions/486734 (first comment on the question)

For any small monoidal category `C`, the representable functor `X ↦ (𝟙_ C ⟶ X)`
carries a lax monoidal structure with unit `ε = 𝟙 (𝟙_ C)` and tensorator
`μ f g = (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)`: `μ` is natural in both variables, associative
up to the associator `α_ X Y Z`, and left and right unital with respect to `λ_ X`
and `ρ_ X`.

Credit: @yhay81

This formalizes the remark in the first comment that `Hom(1, _)` is lax monoidal
(for ordinary monoidal categories); it does not address the question's main problem
of enriched ∞-categories enriched in an enriched ∞-category.
-/

namespace OMA.S_mo_486734

open CategoryTheory MonoidalCategory

def tensorator {C : Type} [Category.{0} C] [MonoidalCategory C] {X Y : C}
    (f : 𝟙_ C ⟶ X) (g : 𝟙_ C ⟶ Y) : 𝟙_ C ⟶ X ⊗ Y :=
  (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)

theorem main :
    ∀ (C : Type) [Category.{0} C] [MonoidalCategory C],
      (∀ {X Y X' Y' : C} (f : 𝟙_ C ⟶ X) (g : 𝟙_ C ⟶ Y) (h : X ⟶ X') (k : Y ⟶ Y'),
        tensorator f g ≫ (h ⊗ₘ k) = tensorator (f ≫ h) (g ≫ k)) ∧
      (∀ {X Y Z : C} (f : 𝟙_ C ⟶ X) (g : 𝟙_ C ⟶ Y) (h : 𝟙_ C ⟶ Z),
        tensorator (tensorator f g) h ≫ (α_ X Y Z).hom =
          tensorator f (tensorator g h)) ∧
      (∀ {X : C} (f : 𝟙_ C ⟶ X), tensorator (𝟙 (𝟙_ C)) f ≫ (λ_ X).hom = f) ∧
      (∀ {X : C} (f : 𝟙_ C ⟶ X), tensorator f (𝟙 (𝟙_ C)) ≫ (ρ_ X).hom = f) := by
  sorry

end OMA.S_mo_486734
