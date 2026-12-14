import OMAStatements.S_mo_68626
import Mathlib

namespace OMA.MO68626

open OMA.S_mo_68626

open OMA.S_mo_68626

theorem main' : 
    ∀ (R : Type) [CommRing R],
      Nonempty (Localization.Away (Polynomial.X : Polynomial R) ≃+* LaurentPolynomial R)
    := by
  intro R _
  exact ⟨(IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial R)) _ _).toRingEquiv⟩

end OMA.MO68626

theorem OMA.solution : type_of% @OMA.S_mo_68626.main := by
  exact OMA.MO68626.main'
