import Mathlib

/-!
# Single ideal generators in perfect Lie rings and idempotent nonassociative rings

Source: https://mathoverflow.net/questions/82810
Credit: @romechenko

The Lie ring case uses the canonical `ℤ`-Lie algebra structure. Finite
generation is generation under the Lie bracket and the relevant scalars.
For the update about arbitrary nonassociative rings, use the nonunital
convention of the linked question and require that products generate the
whole additive group.
-/

namespace OMA.S_mo_82810

def LieGeneration (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Prop :=
  (∃ s : Finset L, LieSubalgebra.lieSpan R L (s : Set L) = ⊤) →
  LieAlgebra.derivedSeries R L 1 = ⊤ →
  ∃ x : L, LieSubmodule.lieSpan R L ({x} : Set L) = ⊤

def NonassociativeGeneration (A : Type) [NonUnitalNonAssocRing A] : Prop :=
  (∃ s : Finset A, NonUnitalSubring.closure (s : Set A) = ⊤) →
  AddSubgroup.closure (Set.range fun ab : A × A => ab.1 * ab.2) = ⊤ →
  ∃ x : A, ∀ I : TwoSidedIdeal A, x ∈ I → I = ⊤

theorem main :
    (∀ (L : Type) [LieRing L], LieGeneration ℤ L) ∧
    (∀ (K L : Type) [Field K] [LieRing L] [LieAlgebra K L], LieGeneration K L) ∧
    (∀ (A : Type) [NonUnitalNonAssocRing A], NonassociativeGeneration A) := by
  sorry

end OMA.S_mo_82810
