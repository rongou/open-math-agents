import Mathlib

namespace OMA.S_mo_70246

open scoped TensorProduct

section

variable (A G : Type*) [CommRing A] [Group G] [MulSemiringAction G A]

/-- The coordinate ring of the affine quotient. -/
abbrev InvariantRing := ↥(FixedPoints.subring A G)

variable (C : Type*) [CommRing C] [Algebra (InvariantRing A G) C]

/-- The coordinate ring of the base change of the atlas to `Spec C`. -/
abbrev AtlasRing := C ⊗[InvariantRing A G] A

/-- The pullback on coordinates of a group element on the base-changed atlas. -/
def atlasAction (g : G) : AtlasRing A G C →+* AtlasRing A G C :=
  (Algebra.TensorProduct.map (AlgHom.id (InvariantRing A G) C)
    (MulSemiringAction.toAlgHom (InvariantRing A G) A g)).toRingHom

/-- The map on coordinates of the atlas projection to the test scheme. -/
def atlasProjection : C →+* AtlasRing A G C :=
  Algebra.TensorProduct.includeLeftRingHom

/-- Sections on the base change of the quotient stack, computed by descent
along its étale atlas. -/
def QuotientStackSections (V : Type*) :=
  {s : LocallyConstant (PrimeSpectrum (AtlasRing A G C)) V //
    ∀ (g : G) (x : PrimeSpectrum (AtlasRing A G C)),
      s (PrimeSpectrum.comap (atlasAction A G C g) x) = s x}

/-- The component of the adjunction unit on the test scheme `Spec C`. -/
def unitOnSections (V : Type*) :
    LocallyConstant (PrimeSpectrum C) V → QuotientStackSections A G C V :=
  fun s =>
    ⟨s.comap ⟨PrimeSpectrum.comap (atlasProjection A G C), PrimeSpectrum.continuous_comap _⟩,
      fun g x => by
        change s (PrimeSpectrum.comap (atlasProjection A G C)
          (PrimeSpectrum.comap (atlasAction A G C g) x)) =
            s (PrimeSpectrum.comap (atlasProjection A G C) x)
        rw [← PrimeSpectrum.comap_comp_apply]
        have h : (atlasAction A G C g).comp (atlasProjection A G C) =
            atlasProjection A G C := by
          ext c
          simp [atlasAction, atlasProjection, Algebra.TensorProduct.includeLeftRingHom]
        rw [h]⟩

end

/--
Schroedinger's cat, https://mathoverflow.net/questions/70246

For an affine scheme over an algebraically closed field of positive
characteristic with an action of a finite group, the adjunction unit on the
constant étale sheaf of ℓ-adic numbers for p from the quotient stack to the
affine quotient is an isomorphism.

The opening sentence is represented by X = Spec A, with the group acting by
K-algebra automorphisms, and X/G = Spec of the invariant ring for the
constant finite group. The sentence
allowing the characteristic to divide the group order leaves that order
unrestricted. The last sentence uses the underlined coefficient as the
ordinary constant sheaf with value ℚ_ℓ on the small étale site and requires
ℓ to be prime and different from the field characteristic.

On an affine étale test scheme Spec C the source sections are locally
constant functions on Spec C. The inverse image is the constant sheaf on the
stack. The pushforward sections over Spec C are the sections on the stack
base change, given by the equalizer for the atlas X ×_{X/G} Spec C.
The two maps from its overlap are the projection and the group action, so this
equalizer is the invariant locally constant functions on the base-changed atlas.
The unit is precomposition with the atlas projection. Affine étale tests
form a basis, and the unit is an isomorphism exactly when its component on
each test is bijective.

The affine test basis is described at https://stacks.math.columbia.edu/tag/04I6
and the flat base change and prime-orbit facts for affine quotients at
https://stacks.math.columbia.edu/tag/0BRE.

For a check in characteristic two, the group of order two swaps two of
three points and fixes the third. With ℓ = 3 and section values in the
subset {0, 1, 2} of ℚ₃, enumeration compared the pullback of all sections
with all invariant atlas sections. The sets agreed, with 9 distinct
sections over the quotient and 81 over the disjoint union of two copies
of the quotient as an affine étale test.
-/
theorem main :
    ∀ (K A G : Type*) [Field K] [IsAlgClosed K] (_ : 0 < ringChar K)
    [CommRing A] [Algebra K A] [Group G] [Finite G] [MulSemiringAction G A]
    [SMulCommClass G K A] (ℓ : ℕ) [Fact ℓ.Prime] (_ : ℓ ≠ ringChar K)
    (C : Type*) [CommRing C] [Algebra (InvariantRing A G) C]
      [Algebra.Etale (InvariantRing A G) C],
      Function.Bijective (unitOnSections A G C (Padic ℓ)) := by
  sorry

end OMA.S_mo_70246
