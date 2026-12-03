import Mathlib
/-! # A relation between ideals and annihilators
https://mathoverflow.net/questions/259764 -/
namespace OMA.S_mo_259764
abbrev MinSpec (R : Type*) [CommRing R] := {p : PrimeSpectrum R // p.asIdeal ∈ minimalPrimes R}
def avoids {R : Type*} [CommRing R] (I : Ideal R) := ∀ p ∈ minimalPrimes R, ¬ I ≤ p
theorem main : ∀ (R : Type*) [CommRing R] [IsReduced R],
    (∀ I J : Ideal R, avoids (I ⊔ J) → ∃ A B : Ideal R, A * B = ⊥ ∧ avoids (I ⊔ A) ∧ avoids (J ⊔ B)) ↔ NormalSpace (MinSpec R) := by sorry
end OMA.S_mo_259764
