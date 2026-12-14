import Mathlib.RingTheory.Localization.FractionRing

/-!
# Extension of ring automorphisms to the fraction field

Source: https://mathoverflow.net/questions/321792 (question body: the action of G on R
extends to an action on the fraction field K = Frac(R)).

For any integral domain `R`, every ring automorphism `σ : R ≃+* R` extends uniquely to a
ring automorphism of `FractionRing R` compatible with `algebraMap R (FractionRing R)`,
yielding an injective group homomorphism `(R ≃+* R) →* (FractionRing R ≃+* FractionRing R)`.

Credit: @yhay81

Not stated here: profinite topology continuity or Galois descent for non-admissible actions.
-/

namespace OMA.S_mo_321792

theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R],
      ∃ Φ : (R ≃+* R) →* (FractionRing R ≃+* FractionRing R),
        Function.Injective Φ ∧
        ∀ (σ : R ≃+* R),
          (∀ r : R, Φ σ (algebraMap R (FractionRing R) r) =
            algebraMap R (FractionRing R) (σ r)) ∧
          ∀ τ : FractionRing R ≃+* FractionRing R,
            (∀ r : R, τ (algebraMap R (FractionRing R) r) =
              algebraMap R (FractionRing R) (σ r)) →
            τ = Φ σ := by
  sorry

end OMA.S_mo_321792
