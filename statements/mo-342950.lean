import Mathlib

namespace OMA.S_mo_342950

open AlgebraicGeometry CategoryTheory BigOperators

universe u v

noncomputable local instance polynomialGrading (σ : Type v) (k : Type u) [Field k] :
    GradedRing (MvPolynomial.homogeneousSubmodule σ k) where
  toGradedMonoid := inferInstance
  toDecomposition := MvPolynomial.decomposition

noncomputable abbrev projectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

noncomputable def projectiveStructure (k : Type u) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
    Spec.map (CommRingCat.ofHom
      ((GradedRing.projZeroRingHom' (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).comp
        MvPolynomial.C))

structure ProjectiveMap {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) where
  dimension : ℕ
  hom : X ⟶ projectiveSpace k dimension
  overBase : hom ≫ projectiveStructure k dimension = s

noncomputable def ProjectiveMap.pullback {k : Type u} [Field k] {X Y : Scheme.{u}}
    {s : X ⟶ Spec (CommRingCat.of k)} {t : Y ⟶ Spec (CommRingCat.of k)}
    (i : Y ⟶ X) (hi : i ≫ s = t) (f : ProjectiveMap s) : ProjectiveMap t where
  dimension := f.dimension
  hom := i ≫ f.hom
  overBase := by rw [Category.assoc, f.overBase, hi]

noncomputable abbrev coordinateOpen (k : Type u) [Field k] {n : ℕ} (j : Fin (n + 1)) :
    (projectiveSpace k n).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X j)

noncomputable def coordinateRatio (k : Type u) [Field k] {n : ℕ} (a j : Fin (n + 1)) :
    Γ(projectiveSpace k n, coordinateOpen k j) :=
  Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X j)
    (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
      (MvPolynomial.isHomogeneous_X k j) 1
      (MvPolynomial.X a) (by simpa using MvPolynomial.isHomogeneous_X k a))

noncomputable def coordinateGerm {k : Type u} [Field k] {X : Scheme.{u}} {n : ℕ}
    (f : X ⟶ projectiveSpace k n) (a j : Fin (n + 1)) (x : X)
    (hx : f x ∈ coordinateOpen k j) : X.presheaf.stalk x :=
  f.stalkMap x ((projectiveSpace k n).presheaf.germ (coordinateOpen k j)
    (f x) hx (coordinateRatio k a j))

def IsVeryAmpleHypersurface {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) (i : Y ⟶ X) : Prop :=
  IsClosedImmersion i ∧ ∃ e : ProjectiveMap s,
    IsClosedImmersion e.hom ∧
    (∃ x : X, e.hom x ∈ coordinateOpen k 0) ∧
    Set.range i = {x : X | e.hom x ∉ coordinateOpen k 0} ∧
    ∀ (y : Y) (j : Fin (e.dimension + 1)) (hy : e.hom (i y) ∈ coordinateOpen k j),
      RingHom.ker (i.stalkMap y).hom =
        Ideal.span {coordinateGerm e.hom 0 j (i y) hy}

structure CurveIn {X : Scheme.{u}} where
  carrier : Scheme.{u}
  ι : carrier ⟶ X
  closedImmersion : IsClosedImmersion ι
  integral : IsIntegral carrier
  dimensionOne : topologicalKrullDim carrier = 1

noncomputable def localMultiplicity {k : Type u} [Field k] {C : Scheme.{u}} {n : ℕ}
    (f : C ⟶ projectiveSpace k n) (a : Fin (n + 1)) (x : C) : ℕ := by
  classical
  exact Finset.univ.sup fun j : Fin (n + 1) =>
    if hx : f x ∈ coordinateOpen k j then
      (Module.length (C.presheaf.stalk x)
        ((C.presheaf.stalk x) ⧸ Ideal.span {coordinateGerm f a j x hx})).toNat
    else 0

noncomputable def hyperplaneDegree {k : Type u} [Field k] {C : Scheme.{u}} {n : ℕ}
    (f : C ⟶ projectiveSpace k n) : ℕ :=
  sSup {d : ℕ | ∃ a : Fin (n + 1), (∃ x : C, f x ∈ coordinateOpen k a) ∧
    d = ∑ᶠ x : C, localMultiplicity f a x}

def IsNef {k : Type u} [Field k] {X : Scheme.{u}}
    {s : X ⟶ Spec (CommRingCat.of k)} {m : ℕ}
    (a : Fin m → ℝ) (f : Fin m → ProjectiveMap s) : Prop :=
  ∀ C : CurveIn (X := X), 0 ≤ ∑ j, a j * (hyperplaneDegree (C.ι ≫ (f j).hom) : ℝ)

/--
MathOverflow question 342950, asked by Edward Teach.
https://mathoverflow.net/questions/342950

Does restriction identify the real nef divisor cone of a smooth projective
variety of dimension at least four with the nef cone of a smooth very ample
hypersurface? In the question, a very ample smooth hypersurface is a smooth
scheme-theoretic hyperplane section in some projective embedding of the
ambient variety. The same embedding exhibits projectivity of the ambient
variety. The base field is taken to be algebraically closed, the geometric
convention for the question's Lefschetz identification. In particular the
closed points of the curves have residue degree one.

A real divisor class is presented by a finite real linear combination of
pullbacks of hyperplane classes. These presentations cover all real divisor
classes since any line bundle is a difference of globally generated ones on
a projective variety. For each integral closed curve, the degree of a
pullback is the sum of local lengths of its intersection with any coordinate
hyperplane that avoids the generic point. The affine chart equations for
this intersection differ by units on overlaps. All eligible hyperplanes
give the same degree, including degree zero for a constant map. Nefness is
the nonnegativity of the resulting real degree on every such curve.
The question grants that restriction identifies the real class spaces by
Lefschetz. Equality of the cones in that identification is expressed as
nefness before restriction if and only if nefness after restriction.

Not stated here: the pseudo-effective cone question and the request for
additional hypotheses are separate parts. Pop's comment resolves the
nef-cone part through Hassett, Lin and Wang, section 3.
https://mathoverflow.net/questions/342950#comment857347_342950

In the dimension-four check, the bidegree (3, 1) equation has coefficients
s³, s²t, st², t³ on the four coordinates of projective 3-space. Three columns
of linear syzygies identify its kernel with the direct sum of three copies of
O(-1). The hypersurface is a product of projective 1-space and
projective 2-space, and O(3,1) is very ample by the Segre-Veronese embedding.
Comparing degrees on lines in the two factors, O(-1,1) has degrees (-1,1)
on the ambient product and (0,1) on the hypersurface, where it is the
pullback of the hyperplane bundle on projective 2-space.
The three syzygies and the two maximal minors -t³ and s³ were checked at
the 24 nonzero pairs in {-2,-1,0,1,2}². The factor degrees were checked by
subtracting (1,0) from (0,1) on the ambient product and from (1,1) on
the hypersurface.
-/
theorem main :
    ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) (t : Y ⟶ Spec (CommRingCat.of k))
    (i : Y ⟶ X) (hi : i ≫ s = t)
    (hX : IsIntegral X) (hs : Smooth s) (ht : Smooth t)
    (hd : 4 ≤ topologicalKrullDim X) (hY : IsVeryAmpleHypersurface s i)
    (m : ℕ) (a : Fin m → ℝ) (f : Fin m → ProjectiveMap s),
    IsNef a f ↔ IsNef a (fun j => (f j).pullback i hi) := by
  sorry

end OMA.S_mo_342950
