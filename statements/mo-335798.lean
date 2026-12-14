import Mathlib

/-!
# Obstructions to locally trivial deformations

Source: https://mathoverflow.net/questions/335798
Asked by pgraf.

For every singular complex projective variety, the second cohomology of its
tangent sheaf is a complete obstruction space for locally trivial deformations.

In the opening sentence, we take a variety to be an integral scheme.
Projectivity means a closed immersion over the complex numbers into
finite-dimensional projective space. The sentence beginning *Now assume*
restricts the question to varieties whose structure morphism is not smooth.

We use the algebraic model of the locally trivial infinitesimal deformation
functor in the question. On a projective complex variety it corresponds to
the analytic functor by induction over small extensions using GAGA for
coherent tangent-sheaf cohomology. On a finite affine open cover its elements are transition
cocycles of automorphisms of the trivial thickenings, taken modulo changes of
local trivialization. These automorphisms fix the marked special fiber.
Every locally trivial infinitesimal deformation is trivial over each affine
open, by induction using the vanishing of first cohomology for the
quasi-coherent tangent sheaf on affines. The finite affine cover computes
tangent-sheaf cohomology since the variety is separated and the tangent sheaf
is quasi-coherent. The Čech complex uses all ordered tuples of indices,
including repeats.

We use the complete obstruction-space convention from the question's discussion
of Sernesi's proposition and the vanishing of the obstruction space. The
classes are natural for maps of small extensions, and a class vanishes
exactly when the marked locally trivial deformation lifts. The coefficient
space for a small extension is the tensor product with its kernel. We use
local Artinian complex algebras with residue field identified with ℂ and
surjections whose kernel is annihilated by the source maximal ideal, as in
Corollary 2.6 and its footnote on small extensions.

Not stated here: The first-order identification with H¹ is background.
The request to repair the proof or find a counterexample concerns how to
resolve the same obstruction-space question.

With identity restriction maps on constant coefficients, we computed both
Čech differentials on the basis cochains of covers with one, two and three
opens and compared their composite with zero. For one open, checked that
the first differential is the identity, giving zero in degree two. For the
nodal ring in the comments, checked that scaling x by 1 + t preserves xy
and that its inverse modulo t³ is 1 - t + t², reducing to 1 - t modulo t².

Bakker, Guenancia and Lehn resolve the question in Corollary 2.6.
https://d-nb.info/1257061763/34#page=7
-/

namespace OMA.S_mo_335798

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct

noncomputable abbrev ComplexPoint := Spec (CommRingCat.of ℂ)

noncomputable instance (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
  MvPolynomial.gradedAlgebra

noncomputable def projectiveSpaceMap (n : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ⟶ ComplexPoint := by
  let constants : ℂ →+* MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0 :=
    { toFun := fun c => ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin (n + 1)) c⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_mul' := fun a b => Subtype.ext (map_mul MvPolynomial.C a b)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun a b => Subtype.ext (map_add MvPolynomial.C a b) }
  exact Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom constants)

def IsComplexProjective {X : Scheme.{0}} (f : X ⟶ ComplexPoint) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceMap n = f

structure AffineCover (X : Scheme.{0}) where
  size : ℕ
  opens : Fin size → X.Opens
  affine : ∀ i, IsAffineOpen (opens i)
  covers : iSup opens = ⊤

section Sections

variable {X : Scheme.{0}} (f : X ⟶ ComplexPoint)

def SectionRing (_ : X ⟶ ComplexPoint) (U : X.Opens) : Type := Γ(X, U)

instance (U : X.Opens) : CommRing (SectionRing f U) :=
  inferInstanceAs (CommRing Γ(X, U))

noncomputable def structureAlgebraMap (U : X.Opens) : ℂ →+* SectionRing f U :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop ≫
    X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

noncomputable instance (U : X.Opens) : Algebra ℂ (SectionRing f U) :=
  (structureAlgebraMap f U).toAlgebra

def sectionRestrict {U V : X.Opens} (h : V ≤ U) : SectionRing f U →ₐ[ℂ] SectionRing f V :=
  { (X.presheaf.map (homOfLE h).op).hom with
    commutes' := fun z => by
      let restrictTop : (W : X.Opens) → (op (⊤ : X.Opens) ⟶ op W) :=
        fun W => (homOfLE (le_top : W ≤ ⊤)).op
      let a : CommRingCat.of ℂ ⟶ Γ(X, ⊤) :=
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop
      have hcomp : restrictTop U ≫ (homOfLE h).op = restrictTop V :=
        Subsingleton.elim _ _
      change ((a ≫ X.presheaf.map (restrictTop U)) ≫
        X.presheaf.map (homOfLE h).op) z = (a ≫ X.presheaf.map (restrictTop V)) z
      rw [Category.assoc, ← Functor.map_comp, hcomp] }

abbrev Derivations (U : X.Opens) :=
  Derivation ℂ (SectionRing f U) (SectionRing f U)

/-- Sections of the tangent sheaf as compatible local derivations. -/
noncomputable def tangentSubmodule (U : X.Opens) :
    Submodule ℂ ((V : Set.Iic U) → Derivations f V.val) where
  carrier := { d | ∀ (V W : Set.Iic U) (h : W.val ≤ V.val) (x : SectionRing f V.val),
    sectionRestrict f h (d V x) = d W (sectionRestrict f h x) }
  zero_mem' := by
    intro V W h x
    simp
  add_mem' := by
    intro d e hd he V W h x
    change sectionRestrict f h (d V x + e V x) =
      d W (sectionRestrict f h x) + e W (sectionRestrict f h x)
    rw [map_add, hd V W h, he V W h]
  smul_mem' := by
    intro c d hd V W h x
    change sectionRestrict f h (c • d V x) = c • d W (sectionRestrict f h x)
    exact ((sectionRestrict f h).toLinearMap.map_smul c (d V x)).trans
      (congrArg (c • ·) (hd V W h x))

noncomputable abbrev Tangent (U : X.Opens) : Type := ↥(tangentSubmodule f U)

noncomputable def tangentRestrict {U V : X.Opens} (h : V ≤ U) :
    Tangent f U →ₗ[ℂ] Tangent f V where
  toFun d := ⟨fun W => d.val ⟨W.val, W.property.trans h⟩,
    fun W Z hWZ x => d.property ⟨W.val, W.property.trans h⟩
      ⟨Z.val, Z.property.trans h⟩ hWZ x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Sections

section Cech

variable {X : Scheme.{0}} (f : X ⟶ ComplexPoint) (U : AffineCover X)

abbrev CechOne := (i j : Fin U.size) → Tangent f (U.opens i ⊓ U.opens j)

abbrev CechTwo := (i j k : Fin U.size) →
  Tangent f (U.opens i ⊓ U.opens j ⊓ U.opens k)

abbrev CechThree := (i j k l : Fin U.size) →
  Tangent f (U.opens i ⊓ U.opens j ⊓ U.opens k ⊓ U.opens l)

noncomputable def cechOneFace (i j : Fin U.size) {V : X.Opens}
    (h : V ≤ U.opens i ⊓ U.opens j) : CechOne f U →ₗ[ℂ] Tangent f V :=
  { toFun := fun c => tangentRestrict f h (c i j)
    map_add' := fun a b => (tangentRestrict f h).map_add (a i j) (b i j)
    map_smul' := fun r a => (tangentRestrict f h).map_smul r (a i j) }

noncomputable def cechTwoFace (i j k : Fin U.size) {V : X.Opens}
    (h : V ≤ U.opens i ⊓ U.opens j ⊓ U.opens k) : CechTwo f U →ₗ[ℂ] Tangent f V :=
  { toFun := fun c => tangentRestrict f h (c i j k)
    map_add' := fun a b => (tangentRestrict f h).map_add (a i j k) (b i j k)
    map_smul' := fun r a => (tangentRestrict f h).map_smul r (a i j k) }

noncomputable def cechDOne : CechOne f U →ₗ[ℂ] CechTwo f U :=
  LinearMap.pi fun i => LinearMap.pi fun j => LinearMap.pi fun k =>
    cechOneFace f U j k (by order) -
    cechOneFace f U i k (by order) +
    cechOneFace f U i j (by order)

noncomputable def cechDTwo : CechTwo f U →ₗ[ℂ] CechThree f U :=
  LinearMap.pi fun i => LinearMap.pi fun j => LinearMap.pi fun k => LinearMap.pi fun l =>
    cechTwoFace f U j k l (by order) -
    cechTwoFace f U i k l (by order) +
    cechTwoFace f U i j l (by order) -
    cechTwoFace f U i j k (by order)

noncomputable abbrev CechCocycles :=
  ↥(LinearMap.ker (cechDTwo f U))

noncomputable def cechCoboundaries : Submodule ℂ (CechCocycles f U) :=
  (LinearMap.range (cechDOne f U)).comap (LinearMap.ker (cechDTwo f U)).subtype

noncomputable abbrev tangentH2 : Type :=
  @HasQuotient.Quotient (CechCocycles f U) (Submodule ℂ (CechCocycles f U))
    (Submodule.hasQuotient (R := ℂ) (M := CechCocycles f U)) (cechCoboundaries f U)

end Cech

/-- Local Artinian complex algebras with identified residue field. -/
structure ArtinBase where
  carrier : Type
  [ring : CommRing carrier]
  [algebra : Algebra ℂ carrier]
  residue : carrier →ₐ[ℂ] ℂ
  finite : Module.Finite ℂ carrier
  nilpotent : IsNilpotent (RingHom.ker residue.toRingHom)

instance (A : ArtinBase) : CommRing A.carrier := A.ring

instance (A : ArtinBase) : Algebra ℂ A.carrier := A.algebra

structure BaseMap (A B : ArtinBase) where
  hom : A.carrier →ₐ[ℂ] B.carrier
  commutes : ∀ a, B.residue (hom a) = A.residue a

/-- A surjection whose kernel is annihilated by the maximal ideal of its source. -/
structure SmallExtension where
  source : ArtinBase
  target : ArtinBase
  projection : BaseMap source target
  surjective : Function.Surjective projection.hom
  small : ∀ a b, source.residue a = 0 → projection.hom b = 0 → a * b = 0

abbrev SmallExtension.kernel (E : SmallExtension) :=
  LinearMap.ker E.projection.hom.toLinearMap

structure ExtensionMap (E E' : SmallExtension) where
  upper : BaseMap E.source E'.source
  lower : BaseMap E.target E'.target
  commutes : ∀ a, E'.projection.hom (upper.hom a) = lower.hom (E.projection.hom a)

def ExtensionMap.onKernel {E E' : SmallExtension} (q : ExtensionMap E E') :
    E.kernel →ₗ[ℂ] E'.kernel :=
  (q.upper.hom.toLinearMap.comp E.kernel.subtype).codRestrict E'.kernel (by
    intro a
    change E'.projection.hom (q.upper.hom a.val) = 0
    rw [q.commutes]
    have ha : E.projection.hom a.val = 0 := a.property
    rw [ha, map_zero])

section Gluing

variable {X : Scheme.{0}} (f : X ⟶ ComplexPoint)

abbrev ThickeningSections (A : ArtinBase) (V : X.Opens) :=
  A.carrier ⊗[ℂ] SectionRing f V

/-- Sections of the sheaf of automorphisms of the trivial thickening that
preserve the base and induce the identity on the marked special fiber. -/
structure ThickeningAut (A : ArtinBase) (U : X.Opens) where
  on : (V : X.Opens) → V ≤ U → ThickeningSections f A V ≃ₐ[ℂ] ThickeningSections f A V
  fixesBase : ∀ V h (a : A.carrier),
    on V h (a ⊗ₜ[ℂ] 1) = a ⊗ₜ[ℂ] 1
  fixesFiber : ∀ V h x,
    Algebra.TensorProduct.map A.residue (AlgHom.id ℂ (SectionRing f V)) (on V h x) =
      Algebra.TensorProduct.map A.residue (AlgHom.id ℂ (SectionRing f V)) x
  compatible : ∀ (V W : X.Opens) (hWV : W ≤ V) (hV : V ≤ U) x,
    Algebra.TensorProduct.map (AlgHom.id ℂ A.carrier) (sectionRestrict f hWV) (on V hV x) =
      on W (hWV.trans hV)
        (Algebra.TensorProduct.map (AlgHom.id ℂ A.carrier) (sectionRestrict f hWV) x)

variable (U : AffineCover X)

structure TransitionCocycle (A : ArtinBase) where
  transition : (i j : Fin U.size) → ThickeningAut f A (U.opens i ⊓ U.opens j)
  cocycle : ∀ (i j k : Fin U.size) (V : X.Opens) (hi : V ≤ U.opens i)
    (hj : V ≤ U.opens j) (hk : V ≤ U.opens k) (x : ThickeningSections f A V),
    (transition i j).on V (le_inf hi hj) ((transition j k).on V (le_inf hj hk) x) =
      (transition i k).on V (le_inf hi hk) x

def SameDeformation {A : ArtinBase} (g g' : TransitionCocycle f U A) : Prop :=
  ∃ changeOfTrivialization : (i : Fin U.size) → ThickeningAut f A (U.opens i),
    ∀ i j (V : X.Opens) (hi : V ≤ U.opens i) (hj : V ≤ U.opens j)
      (x : ThickeningSections f A V),
      (g'.transition i j).on V (le_inf hi hj) ((changeOfTrivialization j).on V hj x) =
        (changeOfTrivialization i).on V hi ((g.transition i j).on V (le_inf hi hj) x)

abbrev DefLT (A : ArtinBase) :=
  Quot (SameDeformation f U (A := A))

/-- The graph of base change on marked locally trivial deformation classes. -/
def BaseChangesTo {A B : ArtinBase} (q : BaseMap A B)
    (a : DefLT f U A) (b : DefLT f U B) : Prop :=
  ∃ (g : TransitionCocycle f U A) (g' : TransitionCocycle f U B),
    Quot.mk _ g = a ∧ Quot.mk _ g' = b ∧
      ∀ (i j : Fin U.size) (V : X.Opens) (hV : V ≤ U.opens i ⊓ U.opens j)
        (x : ThickeningSections f A V),
        Algebra.TensorProduct.map q.hom (AlgHom.id ℂ (SectionRing f V))
            ((g.transition i j).on V hV x) =
          (g'.transition i j).on V hV
            (Algebra.TensorProduct.map q.hom (AlgHom.id ℂ (SectionRing f V)) x)

def IsCompleteObstructionSpace (H : Type) [AddCommGroup H] [Module ℂ H] : Prop :=
  ∃ obstruction : (E : SmallExtension) → DefLT f U E.target → H ⊗[ℂ] E.kernel,
    (∀ (E : SmallExtension) (a : DefLT f U E.target),
      obstruction E a = 0 ↔
        ∃ b : DefLT f U E.source, BaseChangesTo f U E.projection b a) ∧
    (∀ (E E' : SmallExtension) (q : ExtensionMap E E')
      (a : DefLT f U E.target) (a' : DefLT f U E'.target),
      BaseChangesTo f U q.lower a a' →
        (q.onKernel.lTensor H) (obstruction E a) = obstruction E' a')

end Gluing

theorem main :
    ∀ (X : Scheme.{0}) (f : X ⟶ ComplexPoint),
      IsIntegral X → IsComplexProjective f → ¬ Smooth f →
        ∀ U : AffineCover X, IsCompleteObstructionSpace f U (tangentH2 f U) := by
  sorry

end OMA.S_mo_335798
