import Mathlib

open CategoryTheory

namespace OMA.S_mo_85628

/-- MathOverflow 85628, "Characterizing the image of a faithful left adjoint".
Given an adjunction `L ⊣ R` with `L : C ⥤ D` faithful, the asker observes (in the comments)
that the counit is an epimorphism at objects of the essential image of `L`, and asks whether
the converse holds: if the counit `L (R d) ⟶ d` is an epimorphism, is `d` in the essential
image of `L`? The asker adds that in their situation `R` has a further right adjoint, so we
include that hypothesis. `main` states the converse; it is false. -/
theorem main : ∀ (C D : Type) [SmallCategory C] [SmallCategory D] (L : C ⥤ D) (R : D ⥤ C)
    (adj : L ⊣ R), L.Faithful → R.IsLeftAdjoint →
    ∀ d : D, Epi (adj.counit.app d) → L.essImage d := by
  sorry

end OMA.S_mo_85628
