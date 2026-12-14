import Mathlib

/-!
# Vietoris-Begle type result for differentiable fiber bundle

Source: https://mathoverflow.net/questions/415279
Asked by piper1967.
Credit: @evnsnclr

A differentiable fiber bundle with integrally acyclic fiber induces an isomorphism
on integral singular homology in every degree.

The phrase *differentiable fiber bundle* uses the usual smooth-manifold convention
indicated by the smooth-manifolds tag. The total space, base and typical fiber are
finite-dimensional, Hausdorff, second-countable smooth real manifolds without
boundary, and the surjective projection admits smooth local product charts.
The phrase *the fiber has trivial homology* means that the fiber has the homology
of a point, encoded by the degree-zero augmentation being an isomorphism and by
vanishing in positive degrees. The question asks for ordinary singular homology
in the conclusion, including degree zero, with the same integral coefficients.

Ryan Budney's comment explains the use of twisted coefficients for an arbitrary
base. https://mathoverflow.net/questions/415279#comment1065107_415279
For an acyclic fiber the only surviving coefficient system is the constant
degree-zero system, canonically identified by the augmentation.

For products of one or two discrete base points with a one-point fiber, the
computed degree-zero projection matrices had determinant one. For the product
of a circle with the real line, a triangulated cylinder gives a deformation
retract over the circle. Its projection preserves the degree-zero generator.
The integer cycle matrix verified that the face boundaries and the bottom loop
form an integral cycle basis, with the loop mapping to the circle generator.
-/

namespace OMA.S_mo_415279

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Manifold ContDiff

universe u

abbrev EuclideanModel (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable abbrev integralCoefficients : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (ULift.{u} ℤ)

noncomputable abbrev integralHomology (n : ℕ) : TopCat.{u} ⥤ AddCommGrpCat.{u} :=
  (singularHomologyFunctor AddCommGrpCat.{u} n).obj integralCoefficients

/-- A smooth local product chart over a neighborhood of every base point. -/
def HasSmoothLocalTrivializations
    {X Y F : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
    {dx dy df : ℕ}
    [ChartedSpace (EuclideanModel dx) X] [ChartedSpace (EuclideanModel dy) Y]
    [ChartedSpace (EuclideanModel df) F] (f : X → Y) : Prop :=
  ∀ y : Y, ∃ e : Bundle.Trivialization F f,
    y ∈ e.baseSet ∧
    ContMDiffOn 𝓘(ℝ, EuclideanModel dx)
      (𝓘(ℝ, EuclideanModel dy).prod 𝓘(ℝ, EuclideanModel df))
      ∞ e e.source ∧
    ContMDiffOn (𝓘(ℝ, EuclideanModel dy).prod 𝓘(ℝ, EuclideanModel df))
      𝓘(ℝ, EuclideanModel dx)
      ∞ e.toOpenPartialHomeomorph.symm e.target

theorem main :
    ∀ {X Y F : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
    [T2Space X] [T2Space Y] [T2Space F]
    [SecondCountableTopology X] [SecondCountableTopology Y] [SecondCountableTopology F]
    {dx dy df : ℕ}
    [ChartedSpace (EuclideanModel dx) X] [ChartedSpace (EuclideanModel dy) Y]
    [ChartedSpace (EuclideanModel df) F]
    [IsManifold 𝓘(ℝ, EuclideanModel dx) ∞ X]
    [IsManifold 𝓘(ℝ, EuclideanModel dy) ∞ Y]
    [IsManifold 𝓘(ℝ, EuclideanModel df) ∞ F]
    (f : C(X, Y)) (hsurj : Function.Surjective f)
    (htriv : HasSmoothLocalTrivializations (F := F) (dx := dx) (dy := dy) (df := df) f)
    (h₀ : IsIso ((TopCat.of F).singularHomology₀ε integralCoefficients))
    (hpos : ∀ n : ℕ, IsZero ((integralHomology (n + 1)).obj (TopCat.of F))),
    ∀ n : ℕ, IsIso ((integralHomology n).map (TopCat.ofHom f)) := by
  sorry

end OMA.S_mo_415279
