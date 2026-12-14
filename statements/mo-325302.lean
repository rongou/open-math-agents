import Mathlib

/-! Source: https://mathoverflow.net/questions/325302 -/

namespace OMA.S_mo_325302

open scoped BigOperators

noncomputable def residueMultiplicity {A : Type} [CommRing A] {n : ℕ}
    (x : Fin n → MaximalSpectrum A) (p : MaximalSpectrum A) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => x i = p).card

/-- The degree of a finite fibre is the sum of residue degrees weighted by their multiplicities among composition factors. -/
theorem main : ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] [Module.Finite k A],
  ∃ (points : Finset (MaximalSpectrum A)) (s : CompositionSeries (Submodule A A))
      (x : Fin s.length → MaximalSpectrum A),
    (∀ p : MaximalSpectrum A, p ∈ points) ∧ s.head = ⊥ ∧ s.last = ⊤ ∧
    (∀ i, Nonempty
      ((s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype) ≃ₗ[A] A ⧸ (x i).asIdeal)) ∧
    Module.finrank k A =
      ∑ p ∈ points, residueMultiplicity x p * Module.finrank k (A ⧸ p.asIdeal) := by sorry

end OMA.S_mo_325302
