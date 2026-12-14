import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Detection of automorphisms of abelian varieties by their formal group

Source: https://mathoverflow.net/questions/153495
Credit: @yhay81

The question asks whether an automorphism of an abelian variety `A` that
induces the identity on its formal group must already be the identity. As
explained in the first comment, the formal group is defined over the
`m`-adic completion of the local ring `R = O_{A, 0}`, and `R` injects into its
completion (by the Krull Intersection Theorem), so the automorphism induces
the identity on `R` and hence on the function field `K(A) = Frac(R)`.

We formalize this commutative-algebra core for any Noetherian local ring
`(R, m)`:
1. The canonical map `R → ∀ n : ℕ, R ⧸ (m ^ n)` is injective.
2. Any ring endomorphism `φ : R →+* R` inducing the identity on `R ⧸ (m ^ n)`
   for every `n : ℕ` equals `RingHom.id R`.
3. When `R` is an integral domain, any endomorphism `ψ` of `FractionRing R`
   extending such a `φ` equals `RingHom.id (FractionRing R)`.
-/

namespace OMA.S_mo_153495

theorem main :
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
      Function.Injective
        (fun (r : R) (n : ℕ) =>
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) r)) ∧
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (φ : R →+* R),
      (∀ (n : ℕ) (r : R),
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) (φ r) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) r) →
      φ = RingHom.id R) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
      (φ : R →+* R) (ψ : FractionRing R →+* FractionRing R),
      (∀ (n : ℕ) (r : R),
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) (φ r) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) r) →
      ψ.comp (algebraMap R (FractionRing R)) =
        (algebraMap R (FractionRing R)).comp φ →
      ψ = RingHom.id (FractionRing R)) := by
  sorry

end OMA.S_mo_153495
