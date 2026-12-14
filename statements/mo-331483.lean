import Mathlib
/-! # What is the definition of geometrically irreducible closed curve?
https://mathoverflow.net/questions/331483

Affine coordinate-ring criterion: the geometric curve is irreducible exactly when the radical of the extended defining ideal is prime. Closedness here is Zariski closedness.
-/
namespace OMA.S_mo_331483
open scoped TensorProduct
open AlgebraicGeometry

theorem main : ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (I : Ideal A), ringKrullDim (A ⧸ I) = 1 →
    let B := AlgebraicClosure k ⊗[k] A
    let J : Ideal B := I.map (Algebra.TensorProduct.includeRight.toRingHom)
    (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = PrimeSpectrum.zeroLocus (I : Set A) ∧
      IsClosed (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)))) ∧
    (IrreducibleSpace (PrimeSpectrum (B ⧸ J)) ↔ J.radical.IsPrime) := by sorry
end OMA.S_mo_331483
