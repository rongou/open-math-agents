import Mathlib

/-! # Is there an alternating power functor on braided monoidal categories?
Source: https://mathoverflow.net/questions/471372 -/

namespace OMA.S_mo_471372
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidalCategory
universe v u

theorem main : ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear ℂ C],
    let q : (X : C) → (X ⊗ X ⟶ X ⊗ X) := fun X =>
      𝟙 (X ⊗ X) - (2 : ℂ)⁻¹ • (𝟙 (X ⊗ X) - (β_ X X).hom)
    (∀ X, HasCokernel (q X)) →
      ∃ (F : C ⥤ C) (π : (X : C) → (X ⊗ X ⟶ F.obj X))
        (h : ∀ X, q X ≫ π X = 0),
        (∀ X, Nonempty (IsColimit (CokernelCofork.ofπ (π X) (h X)))) ∧
        (∀ (X Y : C) (f : X ⟶ Y), (f ⊗ₘ f) ≫ π Y = π X ≫ F.map f) := by sorry
end OMA.S_mo_471372
