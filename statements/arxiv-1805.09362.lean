import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Equivariant extent comparison for Alexandrov 3-spaces

Conjecture 7.3 of John Harvey and Catherine Searle. The original space and
the round spherical manifold are equivariantly homeomorphic for the two
isometric, fixed-point-free circle actions. The round quotient metric is
specified by a surjection from the unit 3-sphere and its distance formula
for a finite, free subgroup of orientation-preserving linear isometries.

Source: https://ems.press/content/serial-article-files/26639 (Conjecture 7.3)
Preprint: https://arxiv.org/abs/1805.09362
Credit: @samuelmichelich (Codex, gpt-6.2-sol)
-/

namespace OMA.S_arxiv_1805_09362

open scoped BigOperators
open Set

abbrev Ambient := EuclideanSpace ℝ (Fin 4)
abbrev Sphere := Metric.sphere (0 : Ambient) 1

/-- Curvature at least 1 for a compact three-dimensional Alexandrov space.
The vertex-to-opposite-side comparison uses spherical geodesic interpolation
and is written in terms of cosines. -/
def HasSphericalLowerComparison (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ g : ℝ → X, g 0 = x ∧ g (dist x y) = y ∧
    ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (g s) (g t) = |s - t|) ∧
  (∀ x y : X, dist x y ≤ Real.pi) ∧
  ∀ x y z w : X, 0 < dist x y →
    dist x y + dist y z + dist z x < 2 * Real.pi →
    dist x w + dist w y = dist x y →
    Real.cos (dist z w) * Real.sin (dist x y) ≤
      Real.sin (dist w y) * Real.cos (dist z x) +
      Real.sin (dist x w) * Real.cos (dist z y)

/-- The standard round metric of curvature 1 after quotienting by `Γ`.
The formula, together with surjectivity, also identifies the fibers of `π`. -/
def IsRoundQuotient {Y : Type*} [MetricSpace Y]
    (Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)) (π : Sphere → Y) : Prop :=
  Function.Surjective π ∧
    ∀ x y : Sphere, dist (π x) (π y) =
      sInf (Set.range fun g : Γ => Real.arccos (inner ℝ x.val (g.val y.val)))

noncomputable def orbitDist {X : Type*} [MetricSpace X] [MulAction Circle X]
    (x y : X) : ℝ :=
  sInf (Set.range fun t : Circle => dist x (t • y))

/-- The supremum over representatives of q-tuples of orbits equals the
maximum defining the extent on the compact orbit space. -/
noncomputable def orbitExtent {X : Type*} [MetricSpace X] [MulAction Circle X]
    (q : ℕ) : ℝ :=
  sSup (Set.range fun x : Fin q → X =>
    (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j => i < j), orbitDist (x i) (x j)) /
      (q.choose 2 : ℝ))

theorem main :
    ∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y] [CompactSpace X]
      [MulAction Circle X] [MulAction Circle Y]
      [ContinuousSMul Circle X] [ContinuousSMul Circle Y]
      (Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)) (π : Sphere → Y) (e : X ≃ₜ Y),
      Finite Γ →
      (∀ g : Γ, LinearEquiv.det g.val.toLinearEquiv = 1) →
      (∀ (g : Γ) (x : Sphere), g.val x.val = x.val → g = 1) →
      IsRoundQuotient Γ π →
      dimH (Set.univ : Set X) = 3 → HasSphericalLowerComparison X →
      (∀ t : Circle, Isometry (fun x : X => t • x)) →
      (∀ t : Circle, Isometry (fun y : Y => t • y)) →
      (∀ x : X, ∃ t : Circle, t • x ≠ x) →
      (∀ (t : Circle) (x : X), e (t • x) = t • e x) →
      ∀ q : ℕ, 2 ≤ q → orbitExtent (X := X) q ≤ orbitExtent (X := Y) q := by
  sorry

end OMA.S_arxiv_1805_09362
