import Mathlib

namespace OMA.S_mo_308117

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

universe u

section Forms

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

noncomputable abbrev Forms (p : ℕ) := ⋀[B]^p (KaehlerDifferential A B)

noncomputable def formsMap {C : Type u} [CommRing C] [Algebra A C] (p : ℕ)
    (r : B →+* C) (hr : ∀ a, r (algebraMap A B a) = algebraMap A C a) :
    Forms A B p →ₗ[A] Forms A C p := by
  letI : Algebra B C := r.toAlgebra
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun a => (hr a).symm
  let w : AlternatingMap B (KaehlerDifferential A C) (Forms A C p) (Fin p) :=
    { toMultilinearMap := (exteriorPower.ιMulti C p).toMultilinearMap.restrictScalars B
      map_eq_zero_of_eq' := fun v i j h hij =>
        (exteriorPower.ιMulti C p).map_eq_zero_of_eq v h hij }
  exact (exteriorPower.alternatingMapLinearEquiv
    (w.compLinearMap (KaehlerDifferential.map A A B C))).restrictScalars A

/-- The graph of the exterior derivative is generated over the base by
the pairs `(a₀ da₁ ∧ ⋯ ∧ daₚ, da₀ ∧ da₁ ∧ ⋯ ∧ daₚ)`. -/
noncomputable def exteriorDifferentialGraph (p : ℕ) :
    Submodule A (Forms A B p × Forms A B (p + 1)) :=
  Submodule.span A (Set.range fun (c : B × (Fin p → B)) =>
    (c.1 • exteriorPower.ιMulti B p (KaehlerDifferential.D A B ∘ c.2),
     exteriorPower.ιMulti B (p + 1)
       (KaehlerDifferential.D A B ∘ Fin.cons c.1 c.2)))

end Forms

section CechDeRham

variable {A : Type u} [CommRing A]
variable {X : Scheme.{u}} {N : ℕ}

abbrev CechIndex (N q : ℕ) := Fin (q + 1) ↪o Fin (N + 1)

def intersection (U : Fin (N + 1) → X.Opens) {q : ℕ} (J : CechIndex N q) :
    X.Opens :=
  ⨅ i, U (J i)

def face {q : ℕ} (J : CechIndex N (q + 1)) (i : Fin (q + 2)) : CechIndex N q :=
  (Fin.succAboveOrderEmb i).comp J

abbrev intersection_face_le (U : Fin (N + 1) → X.Opens) {q : ℕ}
    (J : CechIndex N (q + 1)) (i : Fin (q + 2)) :
    intersection U J ≤ intersection U (face J i) :=
  le_iInf fun j => iInf_le (fun k => U (J k)) (i.succAbove j)

abbrev sections (V : X.Opens) : Type u := Γ(X, V)

noncomputable def sectionMap (f : X ⟶ Spec (CommRingCat.of A)) (V : X.Opens) :
    A →+* sections V :=
  (f.appLE ⊤ V (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

noncomputable abbrev sectionAlgebra (f : X ⟶ Spec (CommRingCat.of A)) (V : X.Opens) :
    Algebra A (sections V) := (sectionMap f V).toAlgebra

noncomputable abbrev localForms (f : X ⟶ Spec (CommRingCat.of A)) (V : X.Opens) (p : ℕ) :=
  @Forms A (sections V) _ _ (sectionAlgebra f V) p

noncomputable instance localFormsModule
    (f : X ⟶ Spec (CommRingCat.of A)) (V : X.Opens) (p : ℕ) : Module A (localForms f V p) := by
  letI := sectionAlgebra f V
  exact (inferInstance : Module A (Forms A (sections V) p))

noncomputable def restriction (f : X ⟶ Spec (CommRingCat.of A)) (p : ℕ)
    {V W : X.Opens} (e : W ≤ V) : localForms f V p →ₗ[A] localForms f W p := by
  letI := sectionAlgebra f V
  letI := sectionAlgebra f W
  let r := X.presheaf.map (homOfLE e).op
  refine formsMap A (sections V) p r.hom ?_
  intro a
  change (f.appLE ⊤ V (by simp) ≫ r).hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) =
    (f.appLE ⊤ W (by simp)).hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a)
  exact congrArg (fun g : Γ(Spec (CommRingCat.of A), ⊤) ⟶ Γ(X, W) =>
    g.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a))
    (f.appLE_map (U := ⊤) (by simp) (homOfLE e).op)

variable (f : X ⟶ Spec (CommRingCat.of A)) (U : Fin (N + 1) → X.Opens)

noncomputable abbrev Cech (p q : ℕ) := (J : CechIndex N q) → localForms f (intersection U J) p

noncomputable def cechDifferential (p q : ℕ) : Cech f U p q →ₗ[A] Cech f U p (q + 1) := by
  classical
  refine LinearMap.pi fun J => ∑ i : Fin (q + 2), (-1 : A) ^ (i : ℕ) •
    (restriction f p (intersection_face_le U J i)).comp
      (LinearMap.proj (R := A) (φ := fun K => localForms f (intersection U K) p) (face J i))

noncomputable abbrev cechCycles (p q : ℕ) : Submodule A (Cech f U p q) :=
  LinearMap.ker (cechDifferential f U p q)

noncomputable def cechBoundaries (p : ℕ) : (q : ℕ) → Submodule A (Cech f U p q)
  | 0 => ⊥
  | q + 1 => LinearMap.range (cechDifferential f U p q)

noncomputable def boundariesInCycles (p q : ℕ) : Submodule A (cechCycles f U p q) :=
  (cechBoundaries f U p q).comap (cechCycles f U p q).subtype

/-- The Hodge cohomology module is a summand of a finite free module. The
map into the free module kills boundaries, and the map back to cohomology
is represented by a linear map into cocycles since its domain is free. -/
def firstPageFiniteProjective (p q : ℕ) : Prop :=
  ∃ (n : ℕ) (embed : (cechCycles f U p q) →ₗ[A] (Fin n → A))
    (lift : (Fin n → A) →ₗ[A] (cechCycles f U p q)),
    boundariesInCycles f U p q ≤ LinearMap.ker embed ∧
      ∀ z, lift (embed z) - z ∈ boundariesInCycles f U p q

noncomputable def modIdeal (I : Ideal A) (p q : ℕ) : Submodule A (Cech f U p q) :=
  I • ⊤

/-- Surjectivity and injectivity of the comparison on column cohomology
after reduction modulo the ideal, expressed on cocycle representatives. -/
def firstPageBaseChange (I : Ideal A) (p q : ℕ) : Prop :=
  (∀ z : Cech f U p q, cechDifferential f U p q z ∈ modIdeal f U I p (q + 1) →
    ∃ x ∈ cechCycles f U p q, z - x ∈ cechBoundaries f U p q ⊔ modIdeal f U I p q) ∧
  (∀ z ∈ cechCycles f U p q, z ∈ cechBoundaries f U p q ⊔ modIdeal f U I p q →
    z ∈ cechBoundaries f U p q ⊔ I • cechCycles f U p q)

def horizontal (p q : ℕ) (x : Cech f U p q) (y : Cech f U (p + 1) q) : Prop :=
  ∀ J : CechIndex N q,
    (x J, y J) ∈ @exteriorDifferentialGraph A (sections (intersection U J)) _ _
      (sectionAlgebra f (intersection U J)) p

/-- Every column cocycle modulo the ideal extends to a total cocycle in its
column filtration step. For this first-quadrant double complex this is
equivalent to degeneration at the first page. -/
def degenerates (I : Ideal A) : Prop :=
  ∀ (p q : ℕ) (x : Cech f U p q), cechDifferential f U p q x ∈ modIdeal f U I p (q + 1) →
    ∃ (z : ∀ a b : ℕ, Cech f U a b) (h : ∀ a b : ℕ, Cech f U (a + 1) b),
      z p q = x ∧
      (∀ a b, a < p → z a b = 0) ∧
      (∀ a b, horizontal f U a b (z a b) (h a b)) ∧
      (∀ a b, a + (b + 1) = p + q →
        h a (b + 1) + (-1 : A) ^ (a + 1) • cechDifferential f U (a + 1) b (z (a + 1) b) ∈
          modIdeal f U I (a + 1) (b + 1)) ∧
      h (p + q) 0 ∈ modIdeal f U I (p + q + 1) 0

end CechDeRham

section ProjectiveSpace

variable (A : Type u) [CommRing A] (N : ℕ)

abbrev standardGrading := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A

noncomputable instance : GradedAlgebra (standardGrading A N) :=
  MvPolynomial.gradedAlgebra

noncomputable abbrev projectiveSpace := Proj (standardGrading A N)

noncomputable def constantsToDegreeZero : A →+* standardGrading A N 0 where
  toFun a := ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' a b := by ext; simp
  map_mul' a b := by ext; simp

noncomputable def projectiveSpaceMap : projectiveSpace A N ⟶ Spec (CommRingCat.of A) :=
  Proj.toSpecZero (standardGrading A N) ≫
    Spec.map (CommRingCat.ofHom (constantsToDegreeZero A N))

noncomputable def standardCover {X : Scheme.{u}} (j : X ⟶ projectiveSpace A N)
    (i : Fin (N + 1)) : X.Opens :=
  j ⁻¹ᵁ Proj.basicOpen (standardGrading A N) (MvPolynomial.X i)

end ProjectiveSpace

noncomputable def complexStructureMap (A : Type u) [CommRing A] [Algebra ℂ A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (ULift.{u} ℂ)) :=
  Spec.map (CommRingCat.ofHom ((algebraMap ℂ A).comp ULift.ringEquiv.toRingHom))

/--
Jürgen Böhm, https://mathoverflow.net/questions/308117.

For a smooth projective morphism of smooth complex varieties over a smooth
affine complex curve, does degeneration on every closed fiber, together with
local freeness and base change for the Hodge cohomology sheaves, imply relative
Hodge–de Rham degeneration at the first page? This is the implication in the
paragraph beginning I want to prove that the sequence degenerates.

The opening sentence supplies the smoothness, projectivity and dimension
conditions. Varieties are taken to be integral, and the affine base is the
spectrum of its coordinate ring. The smooth map over the complex numbers is
expressed using a universe lift of the ground field. The paragraph defining
the zero page by Čech cohomology supplies the coordinate cover from a closed
projective embedding and the strictly increasing intersection indices. The
total differential uses the convention d + (-1)^p δ in form degree p.

The initial Hodge decomposition paragraph specifies closed points. Thus
the residue field at a maximal ideal I is A / I, and the affine chart
intersections compute its fiber complex by termwise reduction. Reduction by
the zero ideal gives the relative complex on global sections. These detect
vanishing of the differentials on the affine base. The paragraph invoking
Grauert supplies the finite projectivity and first-page comparison hypotheses.

Not stated here: the preliminary argument using Ehresmann, the separate
verification of the page comparison diagrams in Question 2, and the splitting
in Question 3. These address the premises, the method, and a consequence of
the central degeneration implication, respectively.

Controls used the two standard charts of the projective line and Laurent
exponents from -4 through 4. The computed Čech cohomology had one generator
in each of bidegrees (0,0) and (1,1), as expected, and the degree-zero
generator had zero derivative. A double complex with a nonzero second
differential gave no lift for its obstructed class.
-/
theorem main :
    ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra ℂ A],
      ringKrullDim A = 1 →
      Smooth (complexStructureMap A) →
      ∀ (X : Scheme.{u}) [IsIntegral X] (N : ℕ)
        (j : X ⟶ projectiveSpace A N) [IsClosedImmersion j],
        Smooth (j ≫ projectiveSpaceMap A N) →
        let f := j ≫ projectiveSpaceMap A N
        let U := standardCover A N j
        (∀ p q, firstPageFiniteProjective f U p q) →
        (∀ I : Ideal A, I.IsMaximal → ∀ p q, firstPageBaseChange f U I p q) →
        (∀ I : Ideal A, I.IsMaximal → degenerates f U I) →
        degenerates f U ⊥ := by
  sorry

end OMA.S_mo_308117
