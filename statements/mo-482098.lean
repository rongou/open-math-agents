import Mathlib.RingTheory.Kaehler.Basic

/-! # Universal property and finiteness of Kähler differentials
Source: https://mathoverflow.net/questions/482098
Credit: @yhay81

Formalizing the algebraic characterization of Kähler differentials and universally finite
Kähler differentials from Comment 3 of MO 482098:
1. For any commutative $R$-algebra $S$ and $S$-module $M$, the module of Kähler differentials
   $\Omega_{S/R}$ (`KaehlerDifferential R S`) represents the derivation functor:
   there is an $S$-linear isomorphism $(\Omega_{S/R} \to_S M) \simeq_S \mathrm{Der}_R(S, M)$,
   and every $R$-derivation $d : S \to M$ factors uniquely through the universal derivation
   `KaehlerDifferential.D R S`.
2. When $S$ is essentially of finite type over $R$ (`Algebra.EssFiniteType R S`),
   $\Omega_{S/R}$ is finitely generated as an $S$-module (`Module.Finite S (KaehlerDifferential R S)`),
   so it also serves as the universally finite module of Kähler differentials.
-/
namespace OMA.S_mo_482098

theorem main :
    (∀ (R S M : Type) [CommRing R] [CommRing S] [Algebra R S]
      [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M],
      Nonempty ((KaehlerDifferential R S →ₗ[S] M) ≃ₗ[S] Derivation R S M) ∧
      ∀ (d : Derivation R S M),
        ∃! f : KaehlerDifferential R S →ₗ[S] M,
          ∀ x : S, f (KaehlerDifferential.D R S x) = d x) ∧
    (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S],
      Module.Finite S (KaehlerDifferential R S)) := by
  sorry

end OMA.S_mo_482098
