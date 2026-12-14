import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# A smooth complex surface in projective three-space with maximal Picard number

Source: https://mathoverflow.net/questions/153375
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The existence question is for some degree `d ≥ 7`, the range highlighted in
"Weighted surfaces with maximal Picard number" (https://arxiv.org/abs/2506.14037).
The Hodge bound for a smooth degree-`d` hypersurface is
`h^(1,1) = d(2d² − 6d + 7)/3`. On such a surface the Picard group has rank
equal to the Picard number. Line bundles are represented by unit-valued
Čech cocycles on a common trivializing open cover. Independence says that
an integral product is a coboundary only for zero exponents.
-/

namespace OMA.S_mo_153375

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

abbrev PolynomialRing := MvPolynomial (Fin 4) ℂ

abbrev CoordinateRing (f : PolynomialRing) := PolynomialRing ⧸ Ideal.span {f}

noncomputable def degreePiece (f : PolynomialRing) (k : ℕ) :
    AddSubgroup (CoordinateRing f) :=
  ((MvPolynomial.homogeneousSubmodule (Fin 4) ℂ k).toAddSubgroup).map
    (Ideal.Quotient.mk (Ideal.span {f})).toAddMonoidHom

/-- The projective hypersurface's structure morphism to the complex base. -/
noncomputable def toComplex {f : PolynomialRing}
    (A : ℕ → AddSubgroup (CoordinateRing f)) [GradedRing A] (hA : ∀ k, A k = degreePiece f k) :
    Proj A ⟶ Spec (CommRingCat.of ℂ) :=
  let coeff := (Ideal.Quotient.mk (Ideal.span {f})).comp MvPolynomial.C
  let coeffZero := coeff.codRestrict (SetLike.GradeZero.subring A) fun c => by
    change coeff c ∈ A 0
    rw [hA]
    exact ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 4) c, rfl⟩
  Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom coeffZero)

variable {X : Scheme} {ι : Type}

abbrev TransitionFamily (U : ι → X.Opens) :=
  ∀ i j, (Γ(X, U i ⊓ U j))ˣ

noncomputable def restrictUnit {U V : X.Opens} (h : V ≤ U) : (Γ(X, U))ˣ →* (Γ(X, V))ˣ :=
  Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom

def IsCocycle {U : ι → X.Opens} (g : TransitionFamily U) : Prop :=
  ∀ i j k, let W := (U i ⊓ U j) ⊓ U k
    restrictUnit (X := X) (V := W) inf_le_left (g i j) *
      restrictUnit (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (g j k) =
        restrictUnit (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (g i k)

def IsCoboundary {U : ι → X.Opens} (g : TransitionFamily U) : Prop :=
  ∃ h : ∀ i, (Γ(X, U i))ˣ, ∀ i j,
    g i j = restrictUnit inf_le_left (h i) * (restrictUnit inf_le_right (h j))⁻¹

def HasIndependentLineBundles (X : Scheme) (r : ℕ) : Prop :=
  ∃ (ι : Type) (U : ι → X.Opens), (⨆ i, U i) = ⊤ ∧
    ∃ g : Fin r → TransitionFamily U, (∀ a, IsCocycle (g a)) ∧
      ∀ e : Fin r → ℤ,
        IsCoboundary (fun i j => ∏ a : Fin r, g a i j ^ e a) → ∀ a, e a = 0

theorem main :
    ∃ (d : ℕ) (_ : 7 ≤ d) (f : PolynomialRing) (_ : f ≠ 0) (_ : f.IsHomogeneous d)
      (A : ℕ → AddSubgroup (CoordinateRing f)) (grading : GradedRing A)
      (hA : ∀ k, A k = degreePiece f k),
      letI := grading
      Smooth (toComplex A hA) ∧
        HasIndependentLineBundles (Proj A) (d * (2 * d ^ 2 + 7 - 6 * d) / 3) := by
  sorry

end OMA.S_mo_153375
