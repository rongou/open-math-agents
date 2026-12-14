import Mathlib

/-!
# Higgs quotient sheaf of a Higgs bundle

Armando j18eos, https://mathoverflow.net/questions/413831

Does every rank-r Higgs bundle on a smooth complex projective variety of
dimension at least two admit a Higgs quotient sheaf of each rank from
one through r - 1, when r is at least two?

The opening sentence uses variety in the integral-scheme sense and dimension
in the Krull sense. Projectivity means admitting a closed immersion over
the complex numbers into a finite-dimensional projective space, represented
as the Proj of the polynomial ring with its total-degree grading.
Rank means dimension at the generic point. In the definition of Higgs bundle,
a coherent locally free sheaf is represented as a locally free sheaf of
finite presentation, which expresses coherence on this Noetherian scheme.

The vanishing wedge in the question is expressed using contraction against
local vector fields. The relative cotangent sheaf is locally free of finite
rank by smoothness, so a field with values in its tensor product is equivalent
to a linear action of its dual on sections, compatible with restriction.
Contracting its wedge square against two local vector fields gives the
commutator of their two endomorphisms. A local vector field is a complex-linear
derivation of the structure sheaf on an open set, specified on all its subopens.

The question defines a Higgs quotient by invariance of the kernel. A quotient
is a sheaf epimorphism onto a coherent sheaf. The kernel condition is checked
on sections against all local vector fields, again using cotangent local
freeness. The quotient need not be locally free.

Not stated here: the follow-up in the comments asks for a characterization
of irreducible spectral curves. The existence question is the main post.

For the zero Higgs field on a trivial bundle, the coordinate projections
have invariant kernels. For 2 ≤ r ≤ 6 and every 1 ≤ p < r, exact rational
row reduction verified projection rank p and checked that the last r - p
coordinate vectors span a kernel of rank r - p. In particular r = 2 gives
only p = 1. In the rank-two case of Will Sawin's counterexample, the surface
is the product of a smooth projective curve and the projective line. A
quadratic spectral polynomial irreducible over the generic field precludes
an invariant generic line.
https://mathoverflow.net/questions/413831/higgs-quotient-sheaf-of-a-higgs-bundle#comment-1061176
-/

namespace OMA.S_mo_413831

open AlgebraicGeometry CategoryTheory Opposite TopCat TopologicalSpace

noncomputable abbrev ComplexPoint : Scheme := Spec (CommRingCat.of ℂ)

noncomputable def projectiveSpace (m : ℕ) : Scheme :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (m + 1)) (R := ℂ)
  Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ)

noncomputable def projectiveStructure (m : ℕ) : projectiveSpace m ⟶ ComplexPoint :=
  let A := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  let constants : ℂ →+* A 0 :=
    { toFun := fun z => ⟨MvPolynomial.C z, MvPolynomial.isHomogeneous_C (Fin (m + 1)) z⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_mul' := fun x y => Subtype.ext (map_mul MvPolynomial.C x y)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun x y => Subtype.ext (map_add MvPolynomial.C x y) }
  Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom constants)

def IsComplexProjective {X : Scheme} (f : X ⟶ ComplexPoint) : Prop :=
  ∃ (m : ℕ) (i : X ⟶ projectiveSpace m), IsClosedImmersion i ∧ i ≫ projectiveStructure m = f

noncomputable def constantsOn {X : Scheme} (f : X ⟶ ComplexPoint) (U : X.Opens) :
    CommRingCat.of ℂ ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso _).inv ≫ f.appLE ⊤ U (by simp)

abbrev Functions {X : Scheme} (U : X.Opens) := Γ(X, U)

structure VectorField {X : Scheme} (f : X ⟶ ComplexPoint) (U : X.Opens) where
  derivation (V : X.Opens) (h : V ≤ U) :
    (ModuleCat.of (Functions V) (Functions V)).Derivation (constantsOn f V)
  naturality (V W : X.Opens) (h : V ≤ U) (k : W ≤ V) (s : Functions V) :
    X.presheaf.map (homOfLE k).op ((derivation V h).d s) =
      (derivation W (k.trans h)).d (X.presheaf.map (homOfLE k).op s)

def VectorField.restrict {X : Scheme} {f : X ⟶ ComplexPoint} {U V : X.Opens}
    (D : VectorField f U) (h : V ≤ U) : VectorField f V where
  derivation W k := D.derivation W (k.trans h)
  naturality W Z k l s := D.naturality W Z (k.trans h) l s

abbrev ModuleSheaf (X : Scheme) := SheafOfModules X.ringCatSheaf

abbrev Sections {X : Scheme} (E : ModuleSheaf X) (U : X.Opens) := E.val.obj (op U)

instance {X : Scheme} (E : ModuleSheaf X) (U : X.Opens) :
    Module (Functions U) (Sections E U) := (E.val.obj (op U)).isModule

structure HiggsField {X : Scheme} (f : X ⟶ ComplexPoint) (E : ModuleSheaf X) where
  act (U : X.Opens) (D : VectorField f U) : Sections E U →ₗ[Functions U] Sections E U
  linear (U : X.Opens) (a : Functions U) (D₁ D₂ D₃ : VectorField f U)
      (h : ∀ (V : X.Opens) (k : V ≤ U) (s : Functions V),
        (D₃.derivation V k).d s =
          X.presheaf.map (homOfLE k).op a * (D₁.derivation V k).d s + (D₂.derivation V k).d s) :
    act U D₃ = a • act U D₁ + act U D₂
  naturality (U V : X.Opens) (k : V ≤ U) (D : VectorField f U) (s : Sections E U) :
    E.val.map (homOfLE k).op (act U D s) =
      act V (D.restrict k) (E.val.map (homOfLE k).op s)
  integrable (U : X.Opens) (D₁ D₂ : VectorField f U) (s : Sections E U) :
    act U D₁ (act U D₂ s) = act U D₂ (act U D₁ s)

noncomputable def sheafRank {X : Scheme} [IsIntegral X] (E : ModuleSheaf X) : ℕ :=
  let P : _root_.PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) := E.val
  let x : X := genericPoint X
  let stalk : AddCommGrpCat := TopCat.Presheaf.stalk P.presheaf x
  letI : Module X.functionField stalk :=
    inferInstanceAs (Module (X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk P.presheaf x))
  Module.finrank X.functionField stalk

def HasInvariantKernel {X : Scheme} {f : X ⟶ ComplexPoint} {E Q : ModuleSheaf X}
    (φ : HiggsField f E) (q : E ⟶ Q) : Prop :=
  ∀ (U : X.Opens) (D : VectorField f U) (s : Sections E U),
    q.val.app (op U) s = 0 → q.val.app (op U) (φ.act U D s) = 0

theorem main :
    ∀ (X : Scheme) [IsIntegral X] (f : X ⟶ ComplexPoint) [Smooth f],
      IsComplexProjective f → 2 ≤ topologicalKrullDim X →
      ∀ (E : ModuleSheaf X) [E.IsFinitePresentation] [E.IsLocallyFree] (φ : HiggsField f E)
        (r : ℕ), sheafRank E = r → 2 ≤ r → ∀ (p : ℕ), 1 ≤ p → p < r →
          ∃ (Q : ModuleSheaf X) (q : E ⟶ Q),
            Q.IsFinitePresentation ∧ Epi q ∧ sheafRank Q = p ∧ HasInvariantKernel φ q := by
  sorry

end OMA.S_mo_413831
