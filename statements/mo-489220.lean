import Mathlib

namespace OMA.S_mo_489220

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped LaurentPolynomial

universe u

noncomputable abbrev FieldSpec (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of k)

noncomputable def projectiveSpace (k : Type u) [Field k] (m : ℕ) :
    Scheme.{u} :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) :=
    MvPolynomial.gradedAlgebra
  Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)

noncomputable def projectiveSpaceToField (k : Type u) [Field k] (m : ℕ) :
    projectiveSpace k m ⟶ FieldSpec k := by
  let grading := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k
  letI : GradedAlgebra grading := MvPolynomial.gradedAlgebra
  let constants : k →+* grading 0 :=
    { toFun := fun a => ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_mul' := fun a b => Subtype.ext (map_mul MvPolynomial.C a b)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun a b => Subtype.ext (map_add MvPolynomial.C a b) }
  exact Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom constants)

def IsProjectiveOverField {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ FieldSpec k) : Prop :=
  ∃ (m : ℕ) (j : X ⟶ projectiveSpace k m),
    IsClosedImmersion j ∧ j ≫ projectiveSpaceToField k m = p

noncomputable def reducedUnionIdeal {X : Scheme.{u}} {ι : Type*} [Finite ι]
    (C : ι → Closeds X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨⋃ i, (C i : Set X), isClosed_iUnion_of_finite (fun i => (C i).isClosed)⟩

noncomputable def structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

def IsLineBundle {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
    Nonempty (M.restrict U.ι ≅ structureModule U.toScheme)

noncomputable def tensorModules {X : Scheme.{u}} (M N : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (R := X.ringCatSheaf)
    (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModules.Monoidal.tensorObj (R := X.sheaf.obj) M.val N.val)

noncomputable abbrev Gm (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of (LaurentPolynomial k))

noncomputable def gmToField (k : Type u) [Field k] : Gm k ⟶ FieldSpec k :=
  Spec.map (CommRingCat.ofHom LaurentPolynomial.C)

noncomputable def affineBase {k : Type u} [Field k] {A : CommRingCat.{u}}
    (r : k →+* A) : Spec A ⟶ FieldSpec k :=
  Spec.map (CommRingCat.ofHom r)

noncomputable def gmPoint {k : Type u} [Field k] {A : CommRingCat.{u}}
    (r : k →+* A) (a : Aˣ) : Spec A ⟶ Gm k :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ r a))

noncomputable def familyAtUnit {k : Type u} [Field k] {Y : Scheme.{u}}
    {p : Y ⟶ FieldSpec k} (L : (pullback p (gmToField k)).Modules)
    {A : CommRingCat.{u}} (r : k →+* A) (a : Aˣ) :
    (pullback p (affineBase r)).Modules :=
  (Scheme.Modules.pullback
    (pullback.map p (affineBase r) p (gmToField k) (𝟙 Y) (gmPoint r a)
      (𝟙 (FieldSpec k)) (by simp) (by
        rw [Category.comp_id]
        unfold affineBase gmPoint gmToField
        rw [← Spec.map_comp]
        congr 1
        ext b
        exact (LaurentPolynomial.eval₂_C r a b).symm))).obj L

def PicardContainsGm {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ FieldSpec k) : Prop :=
  ∃ (s : FieldSpec k ⟶ Y) (hs : s ≫ p = 𝟙 (FieldSpec k))
    (L : (pullback p (gmToField k)).Modules),
    IsLineBundle L ∧
    Nonempty ((Scheme.Modules.pullback
      (pullback.lift (gmToField k ≫ s) (𝟙 (Gm k)) (by simp [Category.assoc, hs]))).obj L
        ≅ structureModule (Gm k)) ∧
    ∀ (A : CommRingCat.{u}) (r : k →+* A) (a b : Aˣ),
      Nonempty (familyAtUnit L r (a * b) ≅
        tensorModules (familyAtUnit L r a) (familyAtUnit L r b)) ∧
      (Nonempty (familyAtUnit L r a ≅ familyAtUnit L r b) → a = b)

/--
LittleBear, https://mathoverflow.net/questions/489220.

Question 1 asks whether the reduced union of the curves in the given loop
has a copy of the multiplicative group as an algebraic subgroup of its Picard
identity component. The opening sentence gives the smooth projective surface
over an algebraically closed field. Smoothness has relative dimension two,
and projectivity means admitting a closed embedding in projective space.
The next two sentences specify distinct closed points, distinct irreducible
closed curves, and cyclic incidence. The index type has size n + 2, and
addition by one on it wraps at the last index. The sentence defining C as
the reduced sum gives the closed subscheme cut out by the vanishing ideal of
the union. A closed curve has the reduced structure and dimension one.

The gluing comment describes the subgroup by a line bundle on C times Gm.
Its restriction along a k-point of C is required to be trivial up to
isomorphism. Rigidification identifies these classes with the relative
Picard functor, since the cyclic union is proper, geometrically connected
and geometrically reduced. Pullback of the single family gives naturality.
The tensor and injectivity conditions apply over every affine k-scheme,
including nonreduced bases. The induced homomorphism lands in the identity
component by connectedness of Gm. A monomorphism of algebraic groups over
a field is a closed immersion.
https://mathoverflow.net/questions/489220#comment1275728_489220
https://stacks.math.columbia.edu/tag/0B9K
https://www.jmilne.org/math/Books/iAG2022.pdf#page=118

The extended dual graph description in Section 1.2 of Jordan, Ribet and
Scholl also applies to this reduced curve. The specified incidences are
a cycle in that graph even when the curves meet tangentially.
https://arxiv.org/html/2207.13203#S1.SS2

For cycles of sizes two and three, the enumerated component rescalings
over the units of F₅ and F₅[ε]/(ε²) exactly matched the edge labels with
cycle product one. The one-edge labels gave distinct classes for distinct
units in all four cases, including the two parallel incidences at size two.

Not stated here: Question 2 asks about the Albanese map for a more general curve.
-/
theorem main : ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (p : X ⟶ FieldSpec k) (hSmooth : SmoothOfRelativeDimension 2 p)
    (hProjective : IsProjectiveOverField p) (n : ℕ)
    (x : Fin (n + 2) → X) (hx : Function.Injective x)
    (hxClosed : ∀ i, IsClosed ({x i} : Set X))
    (C : Fin (n + 2) → Closeds X) (hC : Function.Injective C)
    (hIrreducible : ∀ i, IsIrreducible (C i : Set X))
    (hCurve : ∀ i, topologicalKrullDim (C i : Set X) = 1)
    (hLoop : ∀ i, x i ∈ (C i : Set X) ∧ x (i + 1) ∈ (C i : Set X)),
    PicardContainsGm ((reducedUnionIdeal C).subschemeι ≫ p) := by
  sorry

end OMA.S_mo_489220
