import Mathlib

/-!
# Comparing cohomology using homotopy fibre

Source: https://mathoverflow.net/questions/333508
Asked by unknownymous.
Credit: @evnsnclr

If every homotopy fibre of a continuous map is n-connected, the induced
pullback on cohomology is an isomorphism in each degree from 0 through n.

The question starts with a map of topological spaces (or homotopy types).
We use its topological-space formulation, with the fibre at y modeled by
pairs of a point x and a path from f(x) to y. The path coordinate has the
compact-open topology. The condition on all homotopy fibres quantifies
over every y in the target. For the question's n-connected condition we
use the usual convention in nonnegative degrees: path-connected, with
trivial homotopy groups in degrees 1 through n at every basepoint.
We read the unqualified cohomology H^* in the sentence introducing f^*
as ordinary unreduced singular cohomology with integer coefficients.
The question's example explicitly uses k ≤ n, so the upper endpoint is
included in the degree range.

Not stated here: The local fibration and group cohomology examples are
special cases of the general comparison asked in the question.

Controls: For the projections from S^1, S^2 and S^3 to a point, compared
the ranks of the integral cellular cohomology groups and their pullback
matrices. Each pullback is the identity in degree zero, an isomorphism
between zero groups in the remaining degrees through n, and fails to be
surjective in degree n+1. Also checked that the degree-zero pullback for
the swap of a discrete two-point space is a permutation matrix with
determinant -1.
-/

namespace OMA.S_mo_333508

open CategoryTheory AlgebraicTopology
open scoped unitInterval

universe u

/-- The fibre of the mapping path fibration over y. -/
abbrev HomotopyFibre {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y) :=
  {p : X × C(I, Y) // p.2 0 = f p.1 ∧ p.2 1 = y}

/-- Connectivity in the usual homotopy-group indexing convention. -/
def IsNConnected (n : ℕ) (Z : Type u) [TopologicalSpace Z] : Prop :=
  PathConnectedSpace Z ∧
    ∀ (i : ℕ), 0 < i → i ≤ n → ∀ z : Z, Subsingleton (HomotopyGroup.Pi i Z z)

/-- Integral singular cohomology, formed by taking the additive Hom into
the integers of the singular chain complex and then taking cohomology. -/
noncomputable def singularCohomology (k : ℕ) : TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  ((singularChainComplexFunctor AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))).op ⋙
    HomologicalComplex.opFunctor AddCommGrpCat.{u} (ComplexShape.down ℕ) ⋙
    ((preadditiveYoneda (C := AddCommGrpCat.{u})).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
    HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) k

theorem main :
    ∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ),
      (∀ y : Y, IsNConnected n (HomotopyFibre f y)) →
      ∀ k : ℕ, k ≤ n → IsIso ((singularCohomology k).map f.op) := by
  sorry

end OMA.S_mo_333508
