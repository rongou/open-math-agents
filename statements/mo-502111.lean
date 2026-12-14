import Mathlib

/-!
# Faithful localization functors

Source: https://mathoverflow.net/questions/502111
Credit: @marcusbuffett
-/

namespace OMA.S_mo_502111

open scoped BigOperators

open CategoryTheory

/-- For a reflective localization, faithfulness is equivalent to the
existence, for every object, of a monomorphism into a local object.
The forgetful functor from spaces to sets provides a faithful example
whose right adjoint is fully faithful, but which is not fully faithful. -/
theorem main :
    (∀ {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}
      (_ : L ⊣ R) [R.Full] [R.Faithful],
      L.Faithful ↔ ∀ X : C, ∃ (Y : D) (f : X ⟶ R.obj Y), Mono f) ∧
    (∃ R : Type ⥤ TopCat.{0}, Nonempty ((forget TopCat.{0}) ⊣ R) ∧
      (forget TopCat.{0}).Faithful ∧ R.Full ∧ R.Faithful ∧ ¬ (forget TopCat.{0}).Full) := by
  sorry

end OMA.S_mo_502111
