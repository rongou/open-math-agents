import Mathlib

/-!
# Higher categorical analogue of concreteness for small categories

Source: https://mathoverflow.net/questions/110048

Faithfulness note: The question asks whether any (small) category can be realized
as a category of small categories with extra structure, analogous to a concrete
category admitting a faithful functor to `Type`. Following the posted answer, every
small category `C` admits a faithful functor `F : C ⥤ Cat` sending each object `t`
to its slice category `Over t` and each morphism `α : s ⟶ t` to postcomposition
`Over.map α : Over s ⥤ Over t`.
-/

namespace OMA.S_mo_110048

open CategoryTheory

theorem main :
    ∀ (C : Type) [SmallCategory C],
      ∃ F : C ⥤ Cat.{0, 0}, F.Faithful := by
  sorry

end OMA.S_mo_110048
