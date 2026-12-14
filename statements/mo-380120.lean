import Mathlib

namespace OMA.S_mo_380120

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators

noncomputable section

abbrev ComplexBase : Scheme := Spec (CommRingCat.of ℂ)

structure Curve where
  scheme : Scheme.{0}
  toBase : scheme ⟶ ComplexBase
  smooth : SmoothOfRelativeDimension 1 toBase
  proper : IsProper toBase
  integral : IsIntegral scheme

local instance (C : Curve) : IsIntegral C.scheme := C.integral

abbrev Curve.over (C : Curve) : Over ComplexBase := Over.mk C.toBase

def globalConstants (C : Curve) :
    CommRingCat.of ℂ ⟶ C.scheme.presheaf.obj (Opposite.op ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ C.toBase.appTop

def localConstants (C : Curve) (x : C.scheme) :
    CommRingCat.of ℂ ⟶ C.scheme.presheaf.stalk x :=
  globalConstants C ≫ C.scheme.presheaf.germ ⊤ x trivial

local instance (C : Curve) (x : C.scheme) :
    Algebra ℂ (C.scheme.presheaf.stalk x) := (localConstants C x).hom.toAlgebra

abbrev RationalDifferential (C : Curve) :=
  KaehlerDifferential ℂ C.scheme.functionField

local instance (C : Curve) (x : C.scheme) :
    IsScalarTower ℂ (C.scheme.presheaf.stalk x) C.scheme.functionField := by
  apply IsScalarTower.of_algebraMap_eq'
  change (localConstants C _).hom = (localConstants C x ≫
    C.scheme.presheaf.stalkSpecializes ((genericPoint_spec C.scheme).specializes trivial)).hom
  apply congrArg CommRingCat.Hom.hom
  unfold localConstants
  rw [Category.assoc]
  exact congrArg (globalConstants C ≫ ·)
    (C.scheme.presheaf.germ_stalkSpecializes
      (U := ⊤) (TopologicalSpace.Opens.mem_top x)
      ((genericPoint_spec C.scheme).specializes trivial)).symm

def vanishingAt (C : Curve) (x : C.scheme) (m : ℕ) :
    Submodule ℂ (RationalDifferential C) :=
  let A := C.scheme.presheaf.stalk x
  let K := C.scheme.functionField
  let I : Ideal A := IsLocalRing.maximalIdeal A
  ((I ^ m • (⊤ : Submodule A (KaehlerDifferential ℂ A))).map
    (KaehlerDifferential.map ℂ ℂ A K)).restrictScalars ℂ

def regularDifferentials (C : Curve) : Submodule ℂ (RationalDifferential C) :=
  ⨅ x : C.scheme, vanishingAt C x 0

def GenusCurve (g : ℕ) :=
  {C : Curve // Module.Finite ℂ (regularDifferentials C) ∧
    Module.finrank ℂ (regularDifferentials C) = g}

abbrev ComplexPoint (X : Over ComplexBase) : Type :=
  Over.mk (𝟙 ComplexBase) ⟶ X

def pointValue {X : Over ComplexBase} (p : ComplexPoint X) : X.left :=
  p.left (IsLocalRing.closedPoint ℂ)

def coordinate {C : Curve} {n : ℕ}
    (p : ComplexPoint (∏ᶜ fun _ : Fin n => C.over)) (i : Fin n) : C.scheme :=
  pointValue (p ≫ Pi.π (fun _ : Fin n => C.over) i)

def multiplicityAt {C : Curve} {n : ℕ} (a : Fin n → ℕ) (p : Fin n → C.scheme)
    (x : C.scheme) : ℕ := by
  classical
  exact ∑ i, if p i = x then a i else 0

def NonSpecial {C : Curve} {n : ℕ} (a : Fin n → ℕ) (p : Fin n → C.scheme) : Prop :=
  ∀ ω : RationalDifferential C,
    (∀ x : C.scheme, ω ∈ vanishingAt C x (multiplicityAt a p x)) → ω = 0

def GenericMarkings (C : Curve) {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∃ U : Set (∏ᶜ fun _ : Fin n => C.over).left, IsOpen U ∧ Dense U ∧
    ∀ p : ComplexPoint (∏ᶜ fun _ : Fin n => C.over),
      pointValue p ∈ U → Function.Injective (coordinate p) ∧ NonSpecial a (coordinate p)

def fiberOverComplex {S : Over ComplexBase} {X : Scheme} (f : X ⟶ S.left)
    (p : ComplexPoint S) : Over ComplexBase :=
  Over.mk (pullback.snd f p.left)

/-- A locus of complex isomorphism classes is open if its inverse image on the
complex points of every algebraic family is Zariski open. -/
def ModuliOpen {g : ℕ} (U : Set (GenusCurve g)) : Prop :=
  (∀ C D : GenusCurve g, Nonempty (C.val.over ≅ D.val.over) → (C ∈ U ↔ D ∈ U)) ∧
  ∀ (S : Over ComplexBase) (_ : LocallyOfFiniteType S.hom) (X : Scheme.{0})
      (f : X ⟶ S.left), SmoothOfRelativeDimension 1 f → IsProper f →
      GeometricallyIntegral f →
      (∀ p : ComplexPoint S, ∃ C : GenusCurve g,
        Nonempty (C.val.over ≅ fiberOverComplex f p)) →
      ∃ V : Set S.left, IsOpen V ∧ ∀ p : ComplexPoint S,
        pointValue p ∈ V ↔ ∃ C ∈ U, Nonempty (C.val.over ≅ fiberOverComplex f p)

def ModuliDense {g : ℕ} (U : Set (GenusCurve g)) : Prop :=
  ∀ V : Set (GenusCurve g), ModuliOpen V → V.Nonempty → (U ∩ V).Nonempty

/--
Source https://mathoverflow.net/questions/380120, asked by Leo Herr.
Q1 is resolved in https://mathoverflow.net/questions/380120#comment969600_380120.

For a general smooth curve of genus g and any fixed nonnegative multiplicities
summing to g + 1, the weighted divisor at general marked points is nonspecial.

Not stated here: Q2, including its degree g subquestion, concerns the distinct
claim for divisors with smaller coefficients.

The author specifies the complex numbers in comment 968861. The opening
sentence and the reference to finitely many Weierstrass points use the usual
smooth proper integral curve convention. Genus is the dimension of regular
differentials. The reference to H¹ of the divisor line bundle specifies
nonspeciality, expressed here by the equivalent absence of a nonzero
canonical differential vanishing along the divisor. Local vanishing to order
m uses the mth power of the maximal ideal times the stalk of differentials.
The multiplicity at a point is the sum of all weights there.

The generic smooth curve ranges over a Zariski open dense locus in moduli,
expressed by testing openness in all smooth proper families of genus g curves
and requiring invariance under isomorphism. Generic marked points range over a
Zariski open dense locus of the scheme product and are distinct there. The
weights can be zero as in the question.

Numerical controls compared the computed kernel dimensions of the vanishing
conditions with the expected dimensions from polynomial divisibility. The
matrices used Taylor coefficients of x^j for 0 ≤ j < g, since dx/y locally
generates the differentials at the tested points with y = ±1. The models
were y² = x + 1 for genus 0 and y² = x^(2g+1) - x + 1 for genera 1 to 3.
Genus 0 at x = 0 with weight (1) and genus 1 at x = 0,1 with weights (1,1)
gave zero kernels. In genus 2 the lists (3), (2,1), (1,1,1), and (2,1,0)
at x-coordinates (0), (0,1), (0,1,-1), and (0,0,1), respectively, gave
zero kernels. In genus 3 the weights (1,1,1,1) gave a zero kernel at
x-coordinates (0,1,-1,0) and a one-dimensional kernel at (0,1,0,1).
Repeated x-coordinates in these tests always represented opposite y-values.
-/
theorem main :
    ∀ (g n : ℕ) (a : Fin n → ℕ), (∑ i, a i) = g + 1 →
      ∃ U : Set (GenusCurve g), ModuliOpen U ∧ ModuliDense U ∧
        ∀ C ∈ U, GenericMarkings C.val a := by
  sorry

end

end OMA.S_mo_380120
