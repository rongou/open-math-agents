import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

namespace OMA.S_mo_292959

/-- For any local homomorphism `φ : R →+* S` between Noetherian local rings, the Krull dimension
of `S` is bounded above by the sum of the Krull dimension of `R` and the Krull dimension of the
closed fiber `F(φ) = S ⧸ φ(m_R)S`. When `φ` is flat, equality holds. Without flatness, strict
inequality can occur even for a surjective local homomorphism between Noetherian local rings. -/
theorem main :
    (∀ {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      [IsNoetherianRing R] [IsNoetherianRing S] (φ : R →+* S) [IsLocalHom φ],
      ringKrullDim S ≤
        ringKrullDim R + ringKrullDim (S ⧸ Ideal.map φ (IsLocalRing.maximalIdeal R))) ∧
    (∀ {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      [IsNoetherianRing R] [IsNoetherianRing S] (φ : R →+* S) [IsLocalHom φ],
      @Module.Flat R S _ _ φ.toModule →
      ringKrullDim S =
        ringKrullDim R + ringKrullDim (S ⧸ Ideal.map φ (IsLocalRing.maximalIdeal R))) ∧
    (∃ (R S : Type) (_ : CommRing R) (_ : CommRing S) (_ : IsLocalRing R) (_ : IsLocalRing S)
      (_ : IsNoetherianRing R) (_ : IsNoetherianRing S) (φ : R →+* S) (_ : IsLocalHom φ),
      Function.Surjective φ ∧
      ringKrullDim S <
        ringKrullDim R + ringKrullDim (S ⧸ Ideal.map φ (IsLocalRing.maximalIdeal R))) := by
  sorry

end OMA.S_mo_292959
