import Mathlib
/-! # What are étale coverings of the spectrum of a discrete valuation ring?
https://mathoverflow.net/questions/446643

An étale family over a DVR is covering exactly when one of its members meets the closed fibre.
-/
namespace OMA.S_mo_446643
open AlgebraicGeometry
theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (ι : Type) (X : ι → Scheme) (f : ∀ i, X i ⟶ Spec (.of R)) [∀ i, Etale (f i)],
    (∀ y : PrimeSpectrum R, ∃ i, ∃ x : X i, f i x = y) ↔
      ∃ i, ∃ x : X i, f i x = IsLocalRing.closedPoint R := by sorry
end OMA.S_mo_446643
