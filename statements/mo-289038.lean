import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Linear.Basic

/-! # Quantum invariant: The canonical 2-tensor
Source: https://mathoverflow.net/questions/289038
Credit: @yhay81

Given an R-linear braided monoidal category C (such as the representation
category of a quantum universal enveloping algebra over k[[hbar]]) where
scalar multiplication by hbar is cancellative on Hom-sets, if the double
braiding minus the identity is divisible by hbar, i.e.
`hbar • t X Y = (β_ X Y).hom ≫ (β_ Y X).hom - 𝟙 (X ⊗ Y)`,
then the canonical 2-tensor `t` is uniquely determined from the braided
monoidal structure alone, is natural in both arguments, and commutes with
the braiding (making the reduction modulo hbar an infinitesimally-braided
monoidal category).
-/
namespace OMA.S_mo_289038

open CategoryTheory MonoidalCategory BraidedCategory

theorem main :
    ∀ (R : Type) [CommRing R] (C : Type) [Category C] [MonoidalCategory C]
      [BraidedCategory C] [Preadditive C] [CategoryTheory.Linear R C]
      (ħ : R),
      (∀ (X Y : C) (f g : X ⟶ Y), ħ • f = ħ • g → f = g) →
      ∀ (t : ∀ (X Y : C), (X ⊗ Y) ⟶ (X ⊗ Y)),
        (∀ (X Y : C), ħ • t X Y = (β_ X Y).hom ≫ (β_ Y X).hom - 𝟙 (X ⊗ Y)) →
        (∀ (t' : ∀ (X Y : C), (X ⊗ Y) ⟶ (X ⊗ Y)),
          (∀ (X Y : C), ħ • t' X Y = (β_ X Y).hom ≫ (β_ Y X).hom - 𝟙 (X ⊗ Y)) →
          ∀ (X Y : C), t' X Y = t X Y) ∧
        (∀ (X X' Y Y' : C) (f : X ⟶ X') (g : Y ⟶ Y'),
          (f ⊗ₘ g) ≫ t X' Y' = t X Y ≫ (f ⊗ₘ g)) ∧
        (∀ (X Y : C),
          t X Y ≫ (β_ X Y).hom = (β_ X Y).hom ≫ t Y X) := by
  sorry

end OMA.S_mo_289038
