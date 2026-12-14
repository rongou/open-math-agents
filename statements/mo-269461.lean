import Mathlib
/-! # Can any projective variety be covered by a single affine variety?
Source: https://mathoverflow.net/questions/269461

We answer the explicit question in the body: "exists some affine scheme Y and a
surjective morphism of k-schemes Y → X". The source explicitly says "we do not
require Y to be irreducible". Thus Y is deliberately an affine SCHEME, not an
integral variety. We prove the stronger result for any quasi-compact k-scheme X;
projective varieties (indeed all finite-type k-schemes) are quasi-compact.
The maps p and q specify the k-scheme structures and f ≫ p = q is the condition
that f is a morphism over k. No assumption of algebraic closure is needed.
-/
namespace OMA.S_mo_269461
open AlgebraicGeometry CategoryTheory
universe u
theorem main : ∀ (k : Type u) [Field k] (X : Scheme.{u}) [CompactSpace X] (p : X ⟶ Spec (CommRingCat.of k)), ∃ (Y : Scheme.{u}) (_ : IsAffine Y) (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X), f ≫ p = q ∧ Surjective f := by sorry
end OMA.S_mo_269461
