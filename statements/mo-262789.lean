import Mathlib

/-!
# Irreducible fibers at nonconstant rational-function points

Source [MathOverflow 262789](https://mathoverflow.net/questions/262789) (Daniel Loughran).
Credit @deepqntm.

Let an integral variety admit a finite dominant map to the affine plane over
`ℚ`. Does some `ℚ(t)`-point of the plane with at least one nonconstant coordinate
have an irreducible fiber? The inclusion of the polynomial coordinate ring
expresses dominance, as in the use of Hilbert irreducibility in the question.
-/

namespace OMA.S_mo_262789

open scoped TensorProduct

universe u

abbrev PlaneCoordinates := MvPolynomial (Fin 2) ℚ

/-- The point's evaluation homomorphism gives the algebra structure used in the fiber. -/
def irreducibleFiber (A : Type u) [CommRing A] [Algebra PlaneCoordinates A]
    (point : Fin 2 → RatFunc ℚ) : Prop :=
  letI : Algebra PlaneCoordinates (RatFunc ℚ) := (MvPolynomial.aeval point).toRingHom.toAlgebra
  IrreducibleSpace (PrimeSpectrum (RatFunc ℚ ⊗[PlaneCoordinates] A))

theorem main :
    ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra PlaneCoordinates A]
      [Module.Finite PlaneCoordinates A],
      Function.Injective (algebraMap PlaneCoordinates A) →
        ∃ point : Fin 2 → RatFunc ℚ,
          (∃ i : Fin 2, point i ∉ Set.range (algebraMap ℚ (RatFunc ℚ))) ∧
          irreducibleFiber A point := by
  sorry

end OMA.S_mo_262789
