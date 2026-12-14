import Mathlib

/-!
# Deformation of complete intersection curves

Source https://mathoverflow.net/questions/157120, asked by user46578.
Credit @evnsnclr

If one curve fiber is cut out by one equation near a closed point, does an open
neighborhood of that point in the total surface meet every curve fiber in a
subscheme cut out by one equation on the corresponding open surface fiber?

The families in projective three-space are embedded over the base in its relative
projective three-space. The phrase family of smooth surfaces means a smooth family
of relative dimension two, with nonempty fibers. The phrase family of curves means
a flat family with nonempty, pure one-dimensional fibers, as in the Hilbert scheme
convention signaled by the hilbert-schemes tag and the comment referring to flat
deformations at https://mathoverflow.net/questions/157120#comment-408218.
The question expressly allows nonreduced curves and a smooth base. Smoothness of
the base is taken over the ground field of projective three-space. The quantifier
over all base points uses scheme-theoretic fibers over their residue fields.

The phrase cut out by just one equation as a subscheme is expressed by a section
whose germs generate the defining ideal on the entire indicated open. In
codimension one on a smooth surface these germs are nonzerodivisors. The condition
checks both the underlying vanishing set and the stalk ideals so it records the
scheme structure even for a nonreduced fiber.

For a control on an affine chart of a projective plane over the base, the
degree-two generator ranks at the origin over F₃ were computed at t = 0, 1, 2.
The ideal (x² - txy) gave ranks 1, 1, 1 and its quotient is free over F₃[t,y]
with basis 1, x. In comparison the ideal (x², txy) gave ranks 1, 2, 2.
In the latter quotient t kills the nonzero class of xy, so it fails the
flatness hypothesis.
-/

namespace OMA.S_mo_157120

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable def projectiveThreeSpace (k : Type u) [Field k] : Scheme.{u} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := k)
  Proj (MvPolynomial.homogeneousSubmodule (Fin 4) k)

noncomputable def projectiveThreeSpaceToSpec (k : Type u) [Field k] :
    projectiveThreeSpace k ⟶ Spec (CommRingCat.of k) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := k)
  let grading := MvPolynomial.homogeneousSubmodule (Fin 4) k
  Proj.toSpecZero grading ≫
    Spec.map (CommRingCat.ofHom ((GradedRing.projZeroRingHom' grading).comp MvPolynomial.C))

def IsCurve (Y : Scheme.{u}) : Prop :=
  Nonempty Y ∧
    ∀ Z : Set Y, Z ∈ irreducibleComponents Y → topologicalKrullDim Z = 1

noncomputable def fiberEmbedding {C X B : Scheme.{u}} {pC : C ⟶ B} {pX : X ⟶ B}
    (i : C ⟶ X) (overBase : i ≫ pX = pC) (b : B) : pC.fiber b ⟶ pX.fiber b :=
  pullback.lift (pC.fiberι b ≫ i) (pC.fiberToSpecResidueField b)
    (by rw [Category.assoc, overBase, pC.fiber_fac])

def CutOutByOneEquation {C X : Scheme.{u}} (i : C ⟶ X) (V : X.Opens) : Prop :=
  ∃ s : Γ(X, V),
    (∀ x : X, ∀ hx : x ∈ V,
      X.presheaf.germ V x hx s ∈ nonZeroDivisors (X.presheaf.stalk x) ∧
        (x ∈ Set.range i ↔ x ∉ X.basicOpen s)) ∧
    ∀ (c : C) (hc : i c ∈ V),
      RingHom.ker (i.stalkMap c).hom = Ideal.span {X.presheaf.germ V (i c) hc s}

theorem main : ∀ (k : Type u) [Field k] (B X C : Scheme.{u})
    (pB : B ⟶ Spec (CommRingCat.of k)) (_ : Smooth pB)
    (pX : X ⟶ B) (_ : SmoothOfRelativeDimension 2 pX)
    (_ : ∀ b : B, Nonempty (pX.fiber b))
    (pC : C ⟶ B) (_ : Flat pC) (_ : ∀ b : B, IsCurve (pC.fiber b))
    (j : X ⟶ pullback (projectiveThreeSpaceToSpec k) pB) (_ : IsClosedImmersion j)
    (_ : j ≫ pullback.snd (projectiveThreeSpaceToSpec k) pB = pX)
    (i : C ⟶ X) (_ : IsClosedImmersion i) (overBase : i ≫ pX = pC)
    (b₀ : B) (x₀ : pC.fiber b₀) (_ : IsClosed ({x₀} : Set (pC.fiber b₀)))
    (U₀ : (pX.fiber b₀).Opens) (_ : fiberEmbedding i overBase b₀ x₀ ∈ U₀)
    (_ : CutOutByOneEquation (fiberEmbedding i overBase b₀) U₀),
    ∃ U : X.Opens, pX.fiberι b₀ (fiberEmbedding i overBase b₀ x₀) ∈ U ∧
      ∀ b : B, (∃ x : pC.fiber b, pX.fiberι b (fiberEmbedding i overBase b x) ∈ U) →
        CutOutByOneEquation (fiberEmbedding i overBase b) (pX.fiberι b ⁻¹ᵁ U) := by
  sorry

end OMA.S_mo_157120
