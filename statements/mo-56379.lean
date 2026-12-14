import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Orientation

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal
noncomputable section
namespace OMA.S_mo_56379
-- MathOverflow 56379. Put the center of mass at the origin.
abbrev Space := EuclideanSpace ℝ (Fin 3)

-- Local extrema of the distance from the mass center on the boundary.
-- Only uniqueness is needed. No smoothness assumption is made.
structure Body (K : Set Space) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  inside : 0 ∈ interior K
  centered : (∫ x in K, x) = 0
  stable : ∀ x ∈ frontier K, ∀ y ∈ frontier K,
    IsLocalMinOn norm (frontier K) x → IsLocalMinOn norm (frontier K) y → x = y
  unstable : ∀ x ∈ frontier K, ∀ y ∈ frontier K,
    IsLocalMaxOn norm (frontier K) x → IsLocalMaxOn norm (frontier K) y → x = y
-- An explicit lower bound for the volume fraction, not an optimality claim.
-- In fact the estimate holds even for the enclosing ball centered at zero.
theorem main : ∀ K : Set Space, Body K →
    (∃ (B : OrthonormalBasis (Fin 3) ℝ Space) (R S T : ℝ),
      0 < R ∧ K ⊆ closedBall 0 R ∧ R/3 ≤ S ∧ R/(3*Real.sqrt 10) ≤ T ∧
      R • B 0 ∈ K ∧ S • B 1 ∈ K ∧ T • B 2 ∈ K ∧
      volume.real (closedBall (0 : Space) R) ≤
        24 * Real.pi * Real.sqrt 10 * volume.real K) ∧
    (∀ (c : Space) (r : ℝ), K ⊆ closedBall c r →
      (∀ (a : Space) (s : ℝ), K ⊆ closedBall a s → r ≤ s) →
      volume.real (closedBall c r) ≤ 24 * Real.pi * Real.sqrt 10 * volume.real K) := by
  sorry

end OMA.S_mo_56379
