import Mathlib

/-!
# Short exact sequence for the structure sheaf of the union of two irreducible subvarieties

Source: https://mathoverflow.net/questions/306788
Credit: @marcusbuffett
-/

open AlgebraicGeometry

namespace OMA.S_mo_306788

def restrictQuotient {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) :
    (R ⧸ I) →+ (R ⧸ J) :=
  (Ideal.quotientMap J (RingHom.id R) h).toAddMonoidHom

/-- On each affine open of the ambient scheme, the sections of the structure
sheaves of the scheme-theoretic union, the two closed subschemes, and their
scheme-theoretic intersection form a short exact sequence. The maps are
diagonal restriction and the difference of the two restrictions. -/
theorem main :
    ∀ (X : Scheme) (I J : X.IdealSheafData) (U : X.affineOpens),
      let A := I.ideal U
      let B := J.ideal U
      let diagonal := (restrictQuotient (inf_le_left : A ⊓ B ≤ A)).prod
        (restrictQuotient (inf_le_right : A ⊓ B ≤ B))
      let difference := (restrictQuotient (le_sup_left : A ≤ A ⊔ B)).coprod
        (-(restrictQuotient (le_sup_right : B ≤ A ⊔ B)))
      Function.Injective diagonal ∧ Function.Exact diagonal difference ∧
        Function.Surjective difference := by
  sorry

end OMA.S_mo_306788
