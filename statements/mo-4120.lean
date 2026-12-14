import Mathlib
/-! # Comparing maps of reduced schemes
Source: https://mathoverflow.net/questions/4120

A positive result for affine localization morphisms: a map lifts if every
 denominator becomes a unit. This result does not require reducedness.
-/
namespace OMA.S_mo_4120
open AlgebraicGeometry CategoryTheory Opposite
 theorem main : ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    (S : Submonoid A) [Algebra A B] [IsLocalization S B]
    (f : A →+* C) (hf : ∀ s : S, IsUnit (f s)),
    ∃ h : Scheme.Spec.obj (op (CommRingCat.of C)) ⟶
        Scheme.Spec.obj (op (CommRingCat.of B)),
      h ≫ Scheme.Spec.map (CommRingCat.ofHom (algebraMap A B)).op =
        Scheme.Spec.map (CommRingCat.ofHom f).op := by sorry
end OMA.S_mo_4120
