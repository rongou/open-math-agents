import Mathlib

/-! # Question about specialization inducing an injection on a finitely generated group
https://mathoverflow.net/questions/508373

The number-field obstruction to Corollary 6.3: in every candidate model the only prime at which the residue field can contain the rationals is the generic prime. -/
namespace OMA.S_mo_508373

theorem main : ∀ (K : Type*) [Field K] [NumberField K] (R : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra.FiniteType ℤ R] [Algebra R K] [IsFractionRing R K] (P : Ideal R) [P.IsPrime], (ℚ →+* P.ResidueField) → P = ⊥ := by
  sorry

end OMA.S_mo_508373
