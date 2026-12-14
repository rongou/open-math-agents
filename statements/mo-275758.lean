import Mathlib.RingTheory.Kaehler.Basic

/-!
# Universal property of Kahler differentials

Source: https://mathoverflow.net/questions/275758 (comment 1: Omega^1 relates to
derivations and hence to 1st-order deformations).

For any commutative ring `R`, commutative `R`-algebra `S`, and `S`-module `M`, there is
an `S`-linear equivalence `(KaehlerDifferential R S →ₗ[S] M) ≃ₗ[S] Derivation R S M`
sending an `S`-linear map `f` to `f.compDer (KaehlerDifferential.D R S)`.

Credit: @yhay81

Not stated here: Verdier's construction of the dualizing sheaf, Serre duality, or the
cotangent complex for local complete intersections.
-/

namespace OMA.S_mo_275758

theorem main :
    ∀ (R S M : Type) [CommRing R] [CommRing S] [Algebra R S]
      [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M],
      ∃ e : (KaehlerDifferential R S →ₗ[S] M) ≃ₗ[S] Derivation R S M,
        ∀ f : KaehlerDifferential R S →ₗ[S] M,
          e f = f.compDer (KaehlerDifferential.D R S) := by
  sorry

end OMA.S_mo_275758
