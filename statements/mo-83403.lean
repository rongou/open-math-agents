import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Flatness and torsion-freeness over a discrete valuation ring

Source: https://mathoverflow.net/questions/83403 (comment on the question)

A comment on the question notes that any dominant morphism from an integral scheme to a
smooth curve is flat, following from the algebraic fact that a module over a discrete
valuation ring (DVR) is flat if and only if it is torsion-free.

We formalize both the module characterization and its affine algebraic consequence:
1. Over a discrete valuation ring `R`, an `R`-module `M` is flat (`Module.Flat R M`) if
   and only if it is torsion-free (`Module.IsTorsionFree R M`).
2. If `R` is a discrete valuation ring, `S` is an integral domain, and `S` is an
   `R`-algebra whose structure map `algebraMap R S` is injective, then `S` is flat over `R`.

Conventions: `IsDiscreteValuationRing`, `Module.Flat`, and `Module.IsTorsionFree` from
Mathlib.

Credit: @yhay81

Not stated: stable curves, contraction of elliptic tails or bridges to cuspidal or
tacnodal curves, and scheme-theoretic dominant morphisms.
-/

namespace OMA.S_mo_83403

theorem main :
    (∀ (R M : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [AddCommGroup M] [Module R M],
      Module.Flat R M ↔ Module.IsTorsionFree R M) ∧
    (∀ (R S : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [CommRing S] [IsDomain S] [Algebra R S],
      Function.Injective (algebraMap R S) → Module.Flat R S) := by
  sorry

end OMA.S_mo_83403
