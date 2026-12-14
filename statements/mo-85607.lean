import Mathlib

/-!
# Order of the inertia group with inseparable residue extension

Source: https://mathoverflow.net/questions/85607
Credit: @futurum-dev

In the finite Galois extension setting of the order calculation, let A be a
Dedekind domain with fraction field K, and B its integral closure in L. Let P
lie above a nonzero prime p of A. Comparing the order of the decomposition
group with that of the residue field automorphism group appears to give the
ramification index times the residue inseparability degree for the order of
inertia. Why does the quoted formula give the ramification index alone?

The first computation is correct. The factor is the inseparability degree,
and the order equals the ramification index exactly for separable residue
extension. The residue fields are written as the quotients by the maximal ideals.
-/

namespace OMA.S_mo_85607

theorem main : ∀ (A K L B : Type) [CommRing A] [IsDedekindDomain A] [Field K] [Field L]
    [CommRing B] [IsDomain B] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
    [Algebra A B] [Algebra B L] [IsScalarTower A B L] [IsIntegralClosure B A L]
    (p : Ideal A) (P : Ideal B) [p.IsMaximal] [P.IsMaximal] [P.LiesOver p],
    letI := Ideal.Quotient.field p
    letI := Ideal.Quotient.field P
    letI := IsIntegralClosure.MulSemiringAction A K L B
    Nat.card (P.inertia (L ≃ₐ[K] L)) =
      P.ramificationIdx A * Field.finInsepDegree (A ⧸ p) (B ⧸ P) ∧
    (Nat.card (P.inertia (L ≃ₐ[K] L)) = P.ramificationIdx A ↔
      Algebra.IsSeparable (A ⧸ p) (B ⧸ P)) := by
  sorry

end OMA.S_mo_85607
