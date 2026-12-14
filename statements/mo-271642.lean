import Mathlib

/-!
# The ideal of intersection of varieties

Source: https://mathoverflow.net/questions/271642
Asker: Mikhail
Credit: @evnsnclr
-/

namespace OMA.S_mo_271642

open AlgebraicGeometry CategoryTheory TopologicalSpace

/-- The ideal of germs obtained from an ideal sheaf on an affine neighborhood. -/
noncomputable def germIdeal {X : Scheme} (I : X.IdealSheafData) (U : X.affineOpens)
    (p : X) (hp : p ∈ U.1) : Ideal (X.presheaf.stalk p) :=
  (I.ideal U).map (X.presheaf.germ U.1 p hp).hom

/-- At a closed point of the intersection, the two conormal subspaces of the ambient
cotangent space have zero intersection exactly when the two tangent spaces span the
ambient tangent space. -/
def transverseAt {X : Scheme} (I₁ I₂ : X.IdealSheafData) (p : X) : Prop :=
  ∀ (U : X.affineOpens) (hp : p ∈ U.1),
    let m := IsLocalRing.maximalIdeal (X.presheaf.stalk p)
    (germIdeal I₁ U p hp ⊔ m ^ 2) ⊓ (germIdeal I₂ U p hp ⊔ m ^ 2) = m ^ 2

/-- Codimension is measured in the intersection, using the coheights of the
irreducible closed subsets of the closure of the nontransverse closed points. -/
def nontransverseCodimAtLeastTwo {X : Scheme} (I₁ I₂ : X.IdealSheafData) : Prop :=
  let Z := (I₁ + I₂).supportSet
  let bad : Set Z := {p | IsClosed ({p} : Set Z) ∧ ¬ transverseAt I₁ I₂ p.val}
  ∀ W : IrreducibleCloseds Z, (W : Set Z) ⊆ closure bad → 2 ≤ Order.coheight W

/--
Mikhail asks at https://mathoverflow.net/questions/271642 whether the sum of the
ideals of two smooth closed subvarieties is radical when their nontransverse
locus has codimension at least two in their intersection.

The opening sentence specifies a smooth algebraic variety over ℂ. We use a
smooth separated finite-type scheme over Spec ℂ, allowing disconnected
components. The second sentence specifies smooth closed subvarieties and their
intersection. We represent the subvarieties by the closed subschemes of their
ideal sheaves and use the support of the sum for the topology of the intersection.

In the final question, points of the variety are classical closed points and
transversality means that the two tangent spaces span the ambient tangent
space. We express this by disjoint conormal subspaces in m/m². We measure
codimension by the minimum of the coheights of the irreducible components of
the closed nontransverse locus, with the condition vacuous for an empty locus.
Checking all irreducible closed subsets of that locus gives the same bound.

For a numerical control, we evaluated the Jacobians of the graph equations on
the grid {-1, 0, 1}³, restricted to their intersection with the zero section.
For the graph of x in affine four-space, the derivative has rank one at all
nine intersection points. For the graph of x² + yz in affine four-space,
eight of nine intersection points have rank one and the origin has rank zero.
The latter intersection is the reduced quadric cone, with nontransverse
locus of codimension two. In both examples rank one is the transversality
threshold. For the graph of (x², xy, xz) in affine six-space, all nine tested
intersection points have rank less than three, the transversality threshold
in that example.
-/
theorem main :
    ∀ {X : Scheme} (π : X ⟶ Spec (CommRingCat.of ℂ)),
      Smooth π → IsSeparated π → QuasiCompact π →
      ∀ I₁ I₂ : X.IdealSheafData,
        Smooth (I₁.subschemeι ≫ π) → Smooth (I₂.subschemeι ≫ π) →
        nontransverseCodimAtLeastTwo I₁ I₂ →
        (I₁ + I₂).radical = I₁ + I₂ := by
  sorry

end OMA.S_mo_271642
