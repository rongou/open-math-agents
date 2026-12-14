import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Length of each boundary component of an Alexandrov surface

Source: https://mathoverflow.net/questions/280110
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

This states the stronger question about each component. The lower curvature
bound is the local comparison-angle condition for geodesic metric spaces.
In dimension two the Alexandrov boundary agrees with the topological
surface boundary. The area uses the Euclidean normalization of Hausdorff
measure.
-/

namespace OMA.S_mo_280110

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The comparison angle between sides of lengths `a` and `b`, opposite
the side of length `c`, in the model plane of curvature `κ`. -/
def comparisonAngle (κ a b c : ℝ) : ℝ :=
  if 0 < κ then
    let k := Real.sqrt κ
    Real.arccos ((Real.cos (k * c) - Real.cos (k * a) * Real.cos (k * b)) /
      (Real.sin (k * a) * Real.sin (k * b)))
  else if κ = 0 then
    Real.arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b))
  else
    let k := Real.sqrt (-κ)
    Real.arccos ((Real.cosh (k * a) * Real.cosh (k * b) - Real.cosh (k * c)) /
      (Real.sinh (k * a) * Real.sinh (k * b)))

/-- Every pair is joined by a unit-speed distance-realizing segment. -/
def geodesicSpace (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X,
    γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y),
        dist (γ s) (γ t) = |s - t|

/-- The local quadruple criterion. In positive curvature the radius
restriction ensures existence of the spherical comparison triangles. -/
def lowerCurvature (κ : ℝ) (X : Type) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ r : ℝ, 0 < r ∧ (0 < κ → r < Real.pi / (4 * Real.sqrt κ)) ∧
    ∀ p ∈ Metric.ball x r, ∀ a ∈ Metric.ball x r,
      ∀ b ∈ Metric.ball x r, ∀ c ∈ Metric.ball x r,
        p ≠ a → p ≠ b → p ≠ c →
        comparisonAngle κ (dist p a) (dist p b) (dist a b) +
            comparisonAngle κ (dist p b) (dist p c) (dist b c) +
            comparisonAngle κ (dist p c) (dist p a) (dist c a) ≤ 2 * Real.pi

/-- Points with no open neighborhood homeomorphic to an open subset of the plane. -/
def surfaceBoundary (X : Type) [MetricSpace X] : Set X :=
  {x | ¬ ∃ (U : Set X) (V : Set (ℝ × ℝ)),
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)}

def area (X : Type) [MetricSpace X] : ℝ≥0∞ := by
  borelize X
  exact ENNReal.ofReal (Real.pi / 4) * Measure.hausdorffMeasure 2 (univ : Set X)

def length {X : Type} [MetricSpace X] (S : Set X) : ℝ≥0∞ := by
  borelize X
  exact Measure.hausdorffMeasure 1 S

theorem main :
    ∀ κ D A : ℝ, 0 < D → 0 < A →
      ∃ C : ℝ, 0 < C ∧
        ∀ (X : Type) [MetricSpace X] [CompactSpace X],
          geodesicSpace X → lowerCurvature κ X → dimH (univ : Set X) = 2 →
          (∀ x y : X, dist x y ≤ D) → ENNReal.ofReal A ≤ area X →
          (surfaceBoundary X).Nonempty →
          ∀ x ∈ surfaceBoundary X,
            ENNReal.ofReal C ≤ length (connectedComponentIn (surfaceBoundary X) x) := by
  sorry

end

end OMA.S_mo_280110
