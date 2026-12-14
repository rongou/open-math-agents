import Mathlib

namespace OMA.S_mo_503638

open scoped TensorProduct

def IsCatenary (A : Type*) [CommRing A] : Prop :=
  ∀ (p q : PrimeSpectrum A), p ≤ q →
    ∀ (c₁ c₂ : LTSeries (PrimeSpectrum A)),
      c₁.head = p → c₁.last = q →
      (∀ (i : Fin c₁.length) (r : PrimeSpectrum A), ¬ (c₁ i.castSucc < r ∧ r < c₁ i.succ)) →
      c₂.head = p → c₂.last = q →
      (∀ (i : Fin c₂.length) (r : PrimeSpectrum A), ¬ (c₂ i.castSucc < r ∧ r < c₂ i.succ)) →
      c₁.length = c₂.length

def IsUniversallyCatenary (R : Type*) [CommRing R] : Prop :=
  ∀ n : ℕ, IsCatenary (MvPolynomial (Fin n) R)

def IsGRingLocal (R : Type) [CommRing R] [IsLocalRing R] : Prop :=
  ∀ (p : Ideal R) [p.IsPrime] (L : Type) [Field L] [Algebra p.ResidueField L]
    [FiniteDimensional p.ResidueField L],
    IsRegularRing (L ⊗[p.ResidueField] p.Fiber (AdicCompletion (IsLocalRing.maximalIdeal R) R))

def IsJ2 (R : Type*) [CommRing R] : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R)),
    IsOpen { P : PrimeSpectrum (MvPolynomial (Fin n) R ⧸ I) |
      IsRegularLocalRing (Localization.AtPrime P.asIdeal) }

def IsExcellentLocal (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] : Prop :=
  IsUniversallyCatenary R ∧ IsGRingLocal R ∧ IsJ2 R

theorem main :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      IsExcellentLocal R →
      ∀ (d : R),
        IsRegularRing (Localization.Away d) →
        IsRegularRing
          (Localization.Away (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R) d)) := by
  sorry

end OMA.S_mo_503638
