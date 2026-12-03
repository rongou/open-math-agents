import Mathlib

/-!
# Recovering spectra after extension of fields

Source: https://mathoverflow.net/questions/293120
Credit: @marcusbuffett
-/

namespace OMA.S_mo_293120

open TensorProduct
open scoped Polynomial

/-- The scalar extension map recovers the Zariski topology as a quotient.
For a normal algebraic extension (in particular an algebraic closure),
its fibers are single orbits. They need not be orbits of field automorphisms for a general field
extension. In the polynomial example the generic point and the point at the
transcendental element have the same contraction, but no automorphism of the
extended polynomial ring can carry the zero ideal to a nonzero prime. -/
theorem main :
    (∀ {k K A : Type*} [Field k] [Field K] [CommRing A] [Algebra k K] [Algebra k A],
      Topology.IsQuotientMap (PrimeSpectrum.comap (algebraMap A (A ⊗[k] K)))) ∧
    (∀ {k K A : Type*} [Field k] [Field K] [CommRing A] [Algebra k K] [Algebra k A]
      [Normal k K] (p q : PrimeSpectrum (A ⊗[k] K)),
      PrimeSpectrum.comap (algebraMap A (A ⊗[k] K)) p =
        PrimeSpectrum.comap (algebraMap A (A ⊗[k] K)) q →
      ∃ e : K ≃ₐ[k] K, PrimeSpectrum.comap
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) e).toRingHom p = q) ∧
    (let K := RatFunc ℚ
     let f : ℚ[X] →+* K[X] := Polynomial.mapRingHom (algebraMap ℚ K)
     ∃ p q : PrimeSpectrum K[X], p.asIdeal = ⊥ ∧ q.asIdeal ≠ ⊥ ∧
       PrimeSpectrum.comap f p = PrimeSpectrum.comap f q ∧
       ∀ e : K[X] ≃+* K[X], PrimeSpectrum.comap e.toRingHom p ≠ q) := by
  sorry

end OMA.S_mo_293120
