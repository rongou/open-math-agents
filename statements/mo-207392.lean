import Mathlib

/-!
# Do discrete valuation rings correspond to local rings of points in fibre?

Source: https://mathoverflow.net/questions/207392
Asked by kesa.

For a surjective morphism of projective curves, take a smooth point Q whose
fibre consists of smooth points. Does every DVR subring of the source
function field containing the image of the stalk at Q equal the image of a
source stalk at a point over Q?

The reference to projective curves with function fields is read as referring
to integral schemes of dimension one admitting closed immersions into
projective spaces over the common base field. Kesa's answer specifies
function fields over an algebraically closed field. The curve morphism and
the projective embeddings are over that field. The sentence saying that the
local rings at Q and at the points above it are DVRs identifies Q as a closed
point in the scheme formulation. Smoothness here is smoothness over the
base field at the given point, expressed by formal smoothness of the stalk
map for a finite type scheme over a field.

Kesa's clarification in comment 514105 asks for the DVR to be itself
contained in the source function field. This is ordinary subring inclusion
and permits smaller fraction fields. The base stalk is included via the
pullback on function fields. Equality with a fibre stalk is equality of
its image under the canonical stalk embedding into the source function field.

Controls used projective lines with affine formula x = t^n - 1 and Q = 0.
For n = 1 the base stalk maps onto the only fibre stalk. For n = 2 in
characteristic zero the base stalk lies in the fixed field of t ↦ -t,
while t belongs to both fibre stalks and is moved by the involution. For
n = 4 the intermediate stalk at t^2 = 1 also lies in that fixed field,
whereas every fibre stalk contains t. The element t^2 belongs to the
intermediate stalk and is moved by t^2 ↦ -t^2 on the intermediate field,
so the base inclusion there is strict. A finite arithmetic check modulo
5 compared the values of t^n - 1 with zero for n = 1, 2, 4, evaluated the
derivative at every root, and compared the values of t and t^2 on the
pairs used in the involution tests.

Not stated here: additional assumptions that would imply the claim and an
explicit counterexample are secondary requests. The statement is the
central yes-or-no claim itself.
-/

namespace OMA.S_mo_207392

open CategoryTheory AlgebraicGeometry

universe u

noncomputable def projectiveSpaceOver (k : Type u) [Field k] (n : ℕ) :
    Over (Spec (CommRingCat.of k)) := by
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  letI : GradedAlgebra grading := MvPolynomial.gradedAlgebra
  exact Over.mk (Proj.toSpecZero grading ≫
    Spec.map (CommRingCat.ofHom
      ((GradedRing.projZeroRingHom' grading).comp MvPolynomial.C)))

def IsProjectiveCurve {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  topologicalKrullDim X = 1 ∧
    ∃ (n : ℕ) (i : X ⟶ (projectiveSpaceOver k n).left),
      IsClosedImmersion i ∧ i ≫ (projectiveSpaceOver k n).hom = s

noncomputable def pullbackFunctionField {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [Surjective f] : Y.functionField →+* X.functionField := by
  have h : f (genericPoint X) = genericPoint Y := by
    apply IsGenericPoint.eq _ (genericPoint_spec Y)
    simpa [Set.image_univ, f.surjective.range_eq] using
      (genericPoint_spec X).image f.continuous
  exact (eqToHom (congrArg Y.presheaf.stalk h.symm) ≫
    f.stalkMap (genericPoint X)).hom

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (C C' : Scheme.{u}) [IsIntegral C] [IsIntegral C']
    (s : C ⟶ Spec (CommRingCat.of k)) (s' : C' ⟶ Spec (CommRingCat.of k))
    (hC : IsProjectiveCurve s) (hC' : IsProjectiveCurve s')
    (φ : C ⟶ C') [Surjective φ] (hφ : φ ≫ s' = s)
    (Q : C') (hQclosed : IsClosed ({Q} : Set C'))
    (hQ : (s'.stalkMap Q).hom.FormallySmooth)
    (hfibre : ∀ P : C, φ P = Q → (s.stalkMap P).hom.FormallySmooth)
    (R : Subring C.functionField) (hR : IsDiscreteValuationRing R)
    (hcontains : ((pullbackFunctionField φ).comp
      (algebraMap (C'.presheaf.stalk Q) C'.functionField)).range ≤ R),
    ∃ P : C, φ P = Q ∧
      R = (algebraMap (C.presheaf.stalk P) C.functionField).range := by
  sorry

end OMA.S_mo_207392

