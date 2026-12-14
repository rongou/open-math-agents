import Mathlib

/-!
# Topos of sheaves on a scheme considered as a functor

Source: https://mathoverflow.net/questions/454972
Credit: @bufoproover

For a commutative ring R, regard Spec R as the functor Hom(R, −) from
fpRing to sets, acting on homomorphisms by postcomposition. Here fpRing
is the full subcategory of commutative rings finitely presented over ℤ,
including the zero ring, and all ring homomorphisms preserve the unit.
There is no finite presentation assumption on R itself.

Can one quickly extract the topos Sh(Spec R) directly from this functor,
without constructing a locally ringed space? The target is the small
Zariski topos of set-valued sheaves on the prime spectrum with its
Zariski topology. The source suggests taking a slice of the topos of
sheaves on the Zariski site as an example, not as a requirement.

The affirmative statement asks for a single assignment whose only input
is the restricted functor, which sends naturally isomorphic inputs to
equivalent categories and recovers the specified topos up to equivalence
for every R. The source does not specify a bound for how quick the
construction must be. Ring carriers and values of the set-valued functors
and sheaves are taken in the same universe.
-/

namespace OMA.S_mo_454972

open CategoryTheory

abbrev fpRingProperty.{u} : ObjectProperty CommRingCat.{u} :=
  fun A => Algebra.FinitePresentation ℤ A

abbrev FpRing.{u} := (fpRingProperty.{u}).FullSubcategory

abbrev restrictedSpec.{u} (R : CommRingCat.{u}) : FpRing.{u} ⥤ Type u :=
  (fpRingProperty.{u}).ι ⋙ coyoneda.obj (Opposite.op R)

abbrev smallZariskiTopos.{u} (R : CommRingCat.{u}) :=
  TopCat.Sheaf (Type u) (TopCat.of (PrimeSpectrum R))

abbrev ToposRecoveryAssignment.{u} :=
  (FpRing.{u} ⥤ Type u) → Cat.{u, u + 1}

theorem main : ∃ recover : ToposRecoveryAssignment,
    (∀ F G, Nonempty (F ≅ G) → Nonempty (↥(recover F) ≌ ↥(recover G))) ∧
    (∀ R : CommRingCat,
      Nonempty (↥(recover (restrictedSpec R)) ≌ smallZariskiTopos R)) := by
  sorry

end OMA.S_mo_454972
