import Mathlib

/-!
# Did anybody study split homotopy cartesian squares in triangulated categories?

Source: https://mathoverflow.net/questions/434379
Credit: @marcusbuffett
-/

namespace OMA.S_mo_434379

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

/-- A split homotopy cartesian square is an ordinary pushout whose two
arrows out of its first vertex are jointly split monic. -/
theorem main : ∀ {T : Type*} [Category T] [Preadditive T] [HasZeroObject T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]
    {A B C D : T} (f' : A ⟶ C) (g' : A ⟶ B) (g : C ⟶ D) (f : B ⟶ D)
    (_ : f' ≫ g = g' ≫ f),
    Triangle.mk (biprod.lift f' g') (biprod.desc g (-f)) (0 : D ⟶ A⟦(1 : ℤ)⟧)
        ∈ distTriang T ↔
      IsPushout f' g' g f ∧
        (∃ (r : C ⟶ A) (s : B ⟶ A), f' ≫ r + g' ≫ s = 𝟙 A) := by
  sorry

end OMA.S_mo_434379
