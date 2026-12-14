import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Functorial lifting criterion for formal smoothness
Source: https://mathoverflow.net/questions/429946
Credit: @yhay81

From the functorial (infinitesimal lifting) criterion for smoothness recalled
in MO 429946: an `R`-algebra `A` is formally smooth over `R` if for every
`R`-algebra `B` and square-zero ideal `I : Ideal B` (`I ^ 2 = ⊥`), every
`R`-algebra homomorphism `A →ₐ[R] B ⧸ I` lifts to an `R`-algebra homomorphism
`A →ₐ[R] B`. We prove:
1. Every polynomial algebra `MvPolynomial σ R` is formally smooth over `R`.
2. Formal smoothness is closed under composition: if `A` is formally smooth
   over `R` and `B` is formally smooth over `A`, then `B` is formally smooth
   over `R`.
-/
namespace OMA.S_mo_429946

/-- Infinitesimal lifting criterion for formal smoothness of an `R`-algebra `A`. -/
def IsFormallySmooth (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra R B] (I : Ideal B),
    I ^ 2 = ⊥ →
    ∀ (φ : A →ₐ[R] B ⧸ I),
      ∃ (ψ : A →ₐ[R] B), (Ideal.Quotient.mkₐ R I).comp ψ = φ

theorem main :
    (∀ (R σ : Type) [CommRing R], IsFormallySmooth R (MvPolynomial σ R)) ∧
    (∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
      [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B],
      IsFormallySmooth R A → IsFormallySmooth A B → IsFormallySmooth R B) := by
  sorry

end OMA.S_mo_429946
