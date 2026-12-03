import Mathlib

/-!
# Symmetric monoidal localization and the product universal property

Source: https://mathoverflow.net/questions/255996
Credit: @marcusbuffett
-/

open CategoryTheory MonoidalCategory

namespace OMA.S_mo_255996

/-- For a tensor-closed multiplicative system, the product of the localization
functor with itself localizes the product class. The localization carries a
symmetric monoidal structure for which the localization functor is braided
strong monoidal. For a class with no identity condition, tensor closure
alone can fail: the localization can invert a map without inverting its
tensor with an identity. -/
theorem main :
    (∀ {C D : Type} [Category C] [Category D] [MonoidalCategory C] [SymmetricCategory C]
      (W : MorphismProperty C) [W.IsMultiplicative]
      (_ : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
        W f → W g → W (f ⊗ₘ g))
      (L : C ⥤ D) [L.IsLocalization W],
      (L.prod L).IsLocalization (W.prod W) ∧
        (∃ M : MonoidalCategory D,
          letI : MonoidalCategory D := M
          ∃ _ : L.Monoidal, ∃ _ : SymmetricCategory D, Nonempty L.Braided)) ∧
    (∃ (C : Type) (cat : Category.{0} C),
      letI : Category.{0} C := cat
      ∃ (M : MonoidalCategory C),
        letI : MonoidalCategory C := M
        ∃ (_ : SymmetricCategory C) (W : MorphismProperty C),
          (∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
            W f → W g → W (f ⊗ₘ g)) ∧
          ∃ (A B Z : C) (f : A ⟶ B), W f ∧ ¬ IsIso (W.Q.map (f ▷ Z))) := by
  sorry

end OMA.S_mo_255996
