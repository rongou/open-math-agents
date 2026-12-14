import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# MathOverflow 109659: Relation between Henselianization and Completion

For a local integral domain `(A, m)` with finitely generated maximal ideal `m`, let `Â` be its
`m`-adic completion (`AdicCompletion (IsLocalRing.maximalIdeal A) A`) and let `A^{alg}` be the
algebraic part `Subalgebra.algebraicClosure A Â`.

We formalize three results answering when the Henselianization `A^h` can be identified with the
algebraic part of the completion `Â`:

1. **General Henselian subalgebra**: Whenever `m` is finitely generated and `A → Â` is injective,
   `A^{alg}` is a Henselian local ring (`HenselianLocalRing`), the structure map `A → A^{alg}` is
   a local homomorphism, and it induces a ring isomorphism on residue fields.
2. **Universal property of Henselianization for characteristic-0 DVRs**: For every discrete
   valuation ring `A` of characteristic `0`, `A^{alg}` is a Henselian local ring satisfying the
   universal property of the Henselianization into every Henselian local domain `C`: every local
   homomorphism `φ : A →+* C` extends uniquely to a local homomorphism `ψ : A^{alg} →+* C`.
3. **Sharpness (algebraic part vs. integral closure)**: For every prime `p`, letting `Z_(p)` be
   the localization of `ℤ` at `(p)`, the algebraic part `(Z_(p))^{alg}` strictly contains `Z_(p)`,
   whereas `integralClosure Z_(p) (Z_(p))̂` is not even a local ring.
-/

namespace OMA.S_mo_109659

/-- The `m`-adic completion of a local ring `A`. -/
abbrev completionOfLocal (A : Type*) [CommRing A] [IsLocalRing A] :=
  AdicCompletion (IsLocalRing.maximalIdeal A) A

/-- The algebraic part of the `m`-adic completion of a local integral domain `A`. -/
noncomputable abbrev algebraicPart (A : Type*) [CommRing A] [IsDomain A] [IsLocalRing A] :
    Subalgebra A (completionOfLocal A) :=
  Subalgebra.algebraicClosure A (completionOfLocal A)

/-- The prime ideal `(p)` in `ℤ` realized as the kernel of `ℤ → ZMod p`. -/
def primeIdealInt (p : ℕ) : Ideal ℤ :=
  RingHom.ker (Int.castRingHom (ZMod p))

instance primeIdealInt_isPrime (p : ℕ) [Fact p.Prime] : (primeIdealInt p).IsPrime :=
  RingHom.ker_isPrime (Int.castRingHom (ZMod p))

/-- The localization of `ℤ` at the prime ideal `(p)`. -/
abbrev ZLoc (p : ℕ) [Fact p.Prime] :=
  Localization.AtPrime (primeIdealInt p)

instance ZLoc_isDomain (p : ℕ) [Fact p.Prime] : IsDomain (ZLoc p) :=
  IsLocalization.isDomain_localization (primeIdealInt p).primeCompl_le_nonZeroDivisors

theorem main :
    (∀ (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A],
      (IsLocalRing.maximalIdeal A).FG →
      Function.Injective (algebraMap A (completionOfLocal A)) →
      ∃ (_ : HenselianLocalRing (algebraicPart A)),
        IsLocalHom (algebraMap A (algebraicPart A)) ∧
        Nonempty (IsLocalRing.ResidueField A ≃+*
          IsLocalRing.ResidueField (algebraicPart A))) ∧
    (∀ (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A],
      ∃ (_ : HenselianLocalRing (algebraicPart A)),
        IsLocalHom (algebraMap A (algebraicPart A)) ∧
        ∀ (C : Type) [CommRing C] [IsDomain C] [HenselianLocalRing C]
          (φ : A →+* C) (_ : IsLocalHom φ),
          ∃! (ψ : algebraicPart A →+* C),
            IsLocalHom ψ ∧ ψ.comp (algebraMap A (algebraicPart A)) = φ) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      (∃ x : algebraicPart (ZLoc p),
        ∀ a : ZLoc p, algebraMap (ZLoc p) (algebraicPart (ZLoc p)) a ≠ x) ∧
      ¬ IsLocalRing (integralClosure (ZLoc p) (completionOfLocal (ZLoc p)))) := by
  sorry

end OMA.S_mo_109659
