import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-!
# Restriction along a functor between small categories has a right adjoint via right Kan extension

Source: https://mathoverflow.net/questions/452394 (question body)

The question notes that for a functor `i : Fin_*^{≤ 2} ↪ Fin_*`, the restriction
(precomposition) functor `i^*` on functor categories has a right adjoint `i_*` given by
right Kan extension.

We formalize this for any functor `i : J ⥤ K` between small categories and any locally
small category `C` having all small limits (`Limits.HasLimitsOfSize.{0, 0} C`): the
restriction functor `(whiskeringLeft J K C).obj i : (K ⥤ C) ⥤ (J ⥤ C)` has a right
adjoint `R : (J ⥤ C) ⥤ (K ⥤ C)` (namely right Kan extension along `i`).

Conventions: `CategoryTheory.SmallCategory`, `whiskeringLeft`, `CategoryTheory.Adjunction`,
and `Limits.HasLimitsOfSize` from Mathlib.

Credit: @yhay81

Not stated: pointed finite sets `Fin_*`, pointed functors `ΓSet` and `Γ_2 Set`, smash
product, Day convolution, and lax monoidal structures on right Kan extensions.
-/

open CategoryTheory

namespace OMA.S_mo_452394

theorem main :
    ∀ (J K C : Type) [SmallCategory J] [SmallCategory K] [SmallCategory C]
      [Limits.HasLimitsOfSize.{0, 0} C] (i : J ⥤ K),
      ∃ R : (J ⥤ C) ⥤ (K ⥤ C), Nonempty ((Functor.whiskeringLeft J K C).obj i ⊣ R) := by
  sorry

end OMA.S_mo_452394
