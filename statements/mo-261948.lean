import Mathlib

/-!
# A[[T]] Noetherian implies A[T] Noetherian

Source: https://mathoverflow.net/questions/261948

The question asks whether Noetherianity of A[T] follows from Noetherianity of A[[T]] without invoking
Hilbert's basis theorem. Formalized: for a commutative ring A, if A[[T]] is Noetherian then so is A[T].
-/

namespace OMA.S_mo_261948

theorem main : ∀ (A : Type*) [CommRing A], IsNoetherianRing (PowerSeries A) →
    IsNoetherianRing (Polynomial A) := by
  sorry
end OMA.S_mo_261948
