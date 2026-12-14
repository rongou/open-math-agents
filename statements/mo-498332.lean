import Mathlib

/-!
# What does an adjunction pair on skeletal categories look like?

Source: https://mathoverflow.net/questions/498332
Credit: @marcusbuffett

A functor between skeletal categories has a right adjoint precisely when every
costructured arrow category of the functor has a terminal object. The object
assigned to each target object by any right adjoint is then uniquely determined.
-/

namespace OMA.S_mo_498332

open CategoryTheory CategoryTheory.Limits

theorem main :
  ∀ {C D : Type*} [Category C] [Category D] (_ : Skeletal C) (_ : Skeletal D)
    (L : C ⥤ D),
    (L.IsLeftAdjoint ↔ ∀ Y : D, HasTerminal (CostructuredArrow L Y)) ∧
      ∀ (R S : D ⥤ C), (L ⊣ R) → (L ⊣ S) → ∀ Y : D, R.obj Y = S.obj Y := by
  sorry

end OMA.S_mo_498332
