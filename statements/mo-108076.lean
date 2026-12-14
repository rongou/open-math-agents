import Mathlib

namespace OMA.S_mo_108076

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped nonZeroDivisors

universe u

noncomputable abbrev fieldSpec (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of k)

abbrev polynomialGrading (k : Type u) [Field k] (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

noncomputable instance (k : Type u) [Field k] (n : ℕ) :
    GradedAlgebra (polynomialGrading k n) :=
  MvPolynomial.gradedAlgebra

noncomputable def projectiveSpaceMap (k : Type u) [Field k] (n : ℕ) :
    Proj (polynomialGrading k n) ⟶ fieldSpec k :=
  Proj.toSpecZero (polynomialGrading k n) ≫ Spec.map (CommRingCat.ofHom
    ((GradedRing.projZeroRingHom' (polynomialGrading k n)).comp MvPolynomial.C))

def IsProjectiveOver {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ fieldSpec k) : Prop :=
  ∃ (n : ℕ) (e : X ⟶ Proj (polynomialGrading k n)),
    IsClosedImmersion e ∧ e ≫ projectiveSpaceMap k n = f

def IsEffectiveCartier {X Y : Scheme.{u}} (i : Y ⟶ X) : Prop :=
  IsClosedImmersion i ∧ ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
    ∃ r : Γ(X, U), r ∈ nonZeroDivisors (Γ(X, U)) ∧ i.ker.ideal U = Ideal.span {r}

abbrev CechOne {X : Scheme.{u}} {n : ℕ} (U : Fin n → X.Opens) :=
  ∀ i j, Γ(X, U i ⊓ U j)

def IsCocycle {X : Scheme.{u}} {n : ℕ} {U : Fin n → X.Opens} (z : CechOne U) : Prop :=
  ∀ i j l,
    X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ⊓ U l ≤ U i ⊓ U j)).op (z i j) +
    X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
      U i ⊓ U j ⊓ U l ≤ U j ⊓ U l)).op (z j l) =
    X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
      U i ⊓ U j ⊓ U l ≤ U i ⊓ U l)).op (z i l)

def IsCoboundary {X : Scheme.{u}} {n : ℕ} {U : Fin n → X.Opens} (z : CechOne U) : Prop :=
  ∃ a : ∀ i, Γ(X, U i), ∀ i j,
    z i j = X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (a j) -
      X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (a i)

noncomputable def scalarSection {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ fieldSpec k) (U : X.Opens) : k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom

def HOneDimensionOne {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ fieldSpec k) : Prop :=
  ∃ (n : ℕ) (U : Fin n → X.Opens), (∀ i, IsAffineOpen (U i)) ∧ (⨆ i, U i) = ⊤ ∧
    ∃ z : CechOne U, IsCocycle z ∧ ¬ IsCoboundary z ∧
      ∀ w : CechOne U, IsCocycle w → ∃ a : k,
        IsCoboundary (U := U) (fun i j => w i j - scalarSection f (U i ⊓ U j) a * z i j)

noncomputable abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

def IsLineBundle {X : Scheme.{u}} (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (L.restrict U.ι ≅ structureModule U.toScheme)

noncomputable def tensor {X : Scheme.{u}} (L M : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) L.val M.val)

noncomputable def pointIdeal (X : Scheme.{u}) (x : X) : X.Modules :=
  kernel (SheafOfModules.unitToPushforwardObjUnit (X.fromSpecResidueField x).toRingCatSheafHom)

def IsAlgebraicallyTrivial {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ fieldSpec k) (L : X.Modules) : Prop :=
  ∃ (T : Scheme.{u}) (t : T ⟶ fieldSpec k) (p q : fieldSpec k ⟶ T)
    (hp : p ≫ t = 𝟙 _) (hq : q ≫ t = 𝟙 _),
    ConnectedSpace T ∧ LocallyOfFiniteType t ∧ QuasiCompact t ∧
    ∃ F : (pullback f t).Modules, IsLineBundle F ∧
      Nonempty ((Scheme.Modules.pullback
        (pullback.lift (𝟙 X) (f ≫ p) (by simp [hp]))).obj F ≅ structureModule X) ∧
      Nonempty ((Scheme.Modules.pullback
        (pullback.lift (𝟙 X) (f ≫ q) (by simp [hq]))).obj F ≅ L)

def AlgebraicallyTrivialLineBundle {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ fieldSpec k) :=
  { L : X.Modules // IsLineBundle L ∧ IsAlgebraicallyTrivial f L }

def PicZero {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ fieldSpec k) :=
  Quot (fun L M : AlgebraicallyTrivialLineBundle f => Nonempty (L.1 ≅ M.1))

def RepresentsPointDifference {X : Scheme.{u}} (x y : X) (L : X.Modules) : Prop :=
  (x = y ∧ Nonempty (L ≅ structureModule X)) ∨
  (x ≠ y ∧ IsEffectiveCartier (X.fromSpecResidueField x) ∧
    IsEffectiveCartier (X.fromSpecResidueField y) ∧
    Nonempty (tensor L (pointIdeal X x) ≅ pointIdeal X y))

abbrev SmoothClosedPoint {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ fieldSpec k) :=
  { x : X // IsClosed ({x} : Set X) ∧ (f.stalkMap x).hom.FormallySmooth }

/--
Source https://mathoverflow.net/questions/108076, asked by tarosano.

Part (1) asks whether every effective Cartier divisor C on a smooth projective
surface over an algebraically closed field of characteristic zero admits the
assignment x ↦ 𝒪_C(x − x₁) into Pic⁰(C) on the closed points of the smooth locus
of a reduced irreducible component C₁ when h¹(C, 𝒪_C) = 1 and x₁ is such a point.

The smooth projective surface in the opening sentence has dimension two at
each closed point. Projectivity is a closed immersion into projective space
over the field. The effective Cartier condition uses local nonzerodivisor
generators of the ideal. The reduced component in the second sentence is the
reduced closed subscheme of an irreducible component with multiplicity one in C.
The dimension of H¹ in that sentence is expressed by a nonzero Čech cohomology
class spanning the quotient of cocycles by coboundaries on a finite affine
cover of the separated curve. The third sentence specifies smoothness on C₁
and closedness. Smoothness is expressed as formal smoothness on stalks because
the component is of finite presentation over the field. Closed points are
rational over the given algebraically closed field. In part (1), Pic⁰ means
isomorphism classes of line bundles algebraically
equivalent to the trivial line bundle, witnessed by a connected family over
the field. The divisor formula uses the reduced point subschemes as Cartier
divisors at distinct points. The formula for equal points is the zero divisor.

For the coordinate triangle in the projective plane, I checked the Čech
coboundary ranks on its standard three affine charts over the rationals.
Laurent exponent cutoffs 0, 1, 2 and 5 all gave cokernel dimension one.
On the line Z = 0 take x₁ = [1:1:0] and x = [1:0:0]. At x the two branch
coordinates are independent modulo the square of the maximal ideal in the
local ring with equation yz = 0. This compares cotangent dimension two there
with the bound of one for a principal ideal.

Not stated here: Part (2) asks whether the assignment is a nonconstant morphism.
It is conditional on the existence asked for in part (1).
-/
theorem main : ∀ {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {S C C₁ : Scheme.{u}} (s : S ⟶ fieldSpec k) [Smooth s]
    (i : C ⟶ S) (j : C₁ ⟶ C)
    (hProjective : IsProjectiveOver s)
    (hSurface : ∀ x : S, IsClosed ({x} : Set S) → ringKrullDim (S.presheaf.stalk x) = 2)
    (hCartier : IsEffectiveCartier i)
    (hReduced : IsReduced C₁) (hClosed : IsClosedImmersion j)
    (hComponent : Set.range j ∈ irreducibleComponents C)
    (hMultiplicity : ∃ η : C₁, IsGenericPoint (j η) (Set.range j) ∧
      _root_.IsReduced (C.presheaf.stalk (j η)))
    (hCohomology : HOneDimensionOne (i ≫ s))
    (x₁ : SmoothClosedPoint ((j ≫ i) ≫ s)),
    ∃ a : SmoothClosedPoint ((j ≫ i) ≫ s) → PicZero (i ≫ s),
      ∀ x, ∃ L : AlgebraicallyTrivialLineBundle (i ≫ s),
        a x = Quot.mk _ L ∧ RepresentsPointDifference (j x.1) (j x₁.1) L.1 := by
  sorry

end OMA.S_mo_108076
