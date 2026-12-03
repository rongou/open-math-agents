import Mathlib

/-!
# Lebesgue’s universal covering problem

Source: https://en.wikipedia.org/wiki/Lebesgue's_universal_covering_problem
Reference: https://arxiv.org/abs/1502.01251, Section 1
Credit: @pRizz

Determine the least area of a convex planar set containing a congruent copy of
every planar set of diameter one. The ambient isometry can depend on the set
being covered. Isometries allow translations, rotations and reflections.

A solution to the value question must identify the exact least area.
-/

namespace OMA.S_wp_lebesgue_s_universal_covering_problem

open MeasureTheory
open scoped ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A convex subset of the Euclidean plane that covers every set of diameter one. -/
def IsUniversalCover (U : Set Plane) : Prop :=
  Convex ℝ U ∧ ∀ A : Set Plane, Metric.ediam A = 1 →
    ∃ e : Plane ≃ᵢ Plane, e '' A ⊆ U

/-- The minimum Lebesgue area among planar universal covers. -/
theorem main : ∃ a : ℝ≥0∞, IsLeast (volume '' {U : Set Plane | IsUniversalCover U}) a := by
  sorry

end OMA.S_wp_lebesgue_s_universal_covering_problem
