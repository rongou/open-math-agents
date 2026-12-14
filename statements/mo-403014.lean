import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Preadditive

namespace OMA.S_mo_403014

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonObj

/-!
# Rings and Semirings in Bimonoidal Categories (MO 403014)

By the Baez–Dolan microcosm principle, defining a ring or semiring object in a
category requires a categorified bimonoidal (rig) structure `(⊕, 0, ⊗, 1)` where
`⊗` distributes over `⊕`.

1. In any preadditive category with binary biproducts, `biprod.desc (𝟙 X) (𝟙 X)`
   provides a canonical commutative addition on `X` compatible with `f + g`.
2. In any `MonoidalPreadditive` category `C` (where `⊗` distributes over `+` and `⊕`),
   any monoid object `MonObj R` automatically gives `(𝟙_ C ⟶ R)` the full
   structure of an associative unital ring (with `1 = η[R]` and
   `f * g = (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ μ[R]`).
3. Tensoring distributes over the biproduct addition `biprod.desc (𝟙 R) (𝟙 R)` via `μ[R]`.
4. By Eckmann–Hilton, in any braided monoidal category `C`, two monoid structures
   on `X` sharing the unit and satisfying the interchange law necessarily coincide
   and are commutative—explaining why a single monoidal structure cannot support
   distinct addition and multiplication without a bimonoidal structure.
-/

/-- Multiplication on global sections `𝟙_ C ⟶ R` induced by a monoid object `MonObj R`. -/
noncomputable def globalMul {C : Type} [Category C] [MonoidalCategory C]
    (R : C) [MonObj R] (f g : 𝟙_ C ⟶ R) : 𝟙_ C ⟶ R :=
  (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ μ[R]

theorem main :
    (∀ (C : Type) [Category C] [Preadditive C] [HasBinaryBiproducts C] (X Y : C) (f g : Y ⟶ X),
      biprod.lift f g ≫ biprod.desc (𝟙 X) (𝟙 X) = f + g ∧
      biprod.lift g f ≫ biprod.desc (𝟙 X) (𝟙 X) = biprod.lift f g ≫ biprod.desc (𝟙 X) (𝟙 X)) ∧
    (∀ (C : Type) [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
      (R : C) [MonObj R] (f g h : 𝟙_ C ⟶ R),
      globalMul R (globalMul R f g) h = globalMul R f (globalMul R g h) ∧
      globalMul R η[R] f = f ∧
      globalMul R f η[R] = f ∧
      globalMul R (f + g) h = globalMul R f h + globalMul R g h ∧
      globalMul R f (g + h) = globalMul R f g + globalMul R f h) ∧
    (∀ (C : Type) [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
      [HasBinaryBiproducts C] (R X Y : C) [MonObj R]
      (f g : X ⟶ R) (h : Y ⟶ R),
      ((biprod.lift f g ≫ biprod.desc (𝟙 R) (𝟙 R)) ⊗ₘ h) ≫ μ[R] =
        (f ⊗ₘ h) ≫ μ[R] + (g ⊗ₘ h) ≫ μ[R] ∧
      (h ⊗ₘ (biprod.lift f g ≫ biprod.desc (𝟙 R) (𝟙 R))) ≫ μ[R] =
        (h ⊗ₘ f) ≫ μ[R] + (h ⊗ₘ g) ≫ μ[R]) ∧
    (∀ (C : Type) [Category C] [MonoidalCategory C] [BraidedCategory C] (X : C)
      (m₁ m₂ : MonObj X),
      @MonObj.one _ _ _ X m₁ = @MonObj.one _ _ _ X m₂ →
      (@MonObj.mul _ _ _ X m₁ ⊗ₘ @MonObj.mul _ _ _ X m₁) ≫ @MonObj.mul _ _ _ X m₂ =
        tensorμ X X X X ≫ (@MonObj.mul _ _ _ X m₂ ⊗ₘ @MonObj.mul _ _ _ X m₂) ≫
          @MonObj.mul _ _ _ X m₁ →
      @MonObj.mul _ _ _ X m₁ = @MonObj.mul _ _ _ X m₂ ∧
      (β_ X X).hom ≫ @MonObj.mul _ _ _ X m₁ = @MonObj.mul _ _ _ X m₁) := by
  sorry

end OMA.S_mo_403014
