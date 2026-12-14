import Mathlib

/-!
# When is Hausdorff measure locally finite?

Source: https://mathoverflow.net/questions/260297
Credit: @marcusbuffett

A sufficient condition on a compact set is a uniform bound on the
number of cover sets times their diameter bound to the critical power,
along scales tending to zero. Compactness alone fails even at positive
Hausdorff dimension, as shown by parallel unit segments accumulating
on another unit segment.
-/

namespace OMA.S_mo_260297

open Set Filter MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal NNReal

theorem main :
    (∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (α : ℝ≥0) (K : Set X) (C : ℝ≥0) (m : ℕ → ℕ) (r : ℕ → ℝ≥0∞)
      (U : ∀ n, Fin (m n) → Set X),
      Tendsto r atTop (𝓝 0) →
      (∀ n i, Metric.ediam (U n i) ≤ r n) →
      (∀ n, K ⊆ ⋃ i, U n i) →
      (∀ n, (m n : ℝ≥0∞) * r n ^ (α : ℝ) ≤ C) →
        hausdorffMeasure (α : ℝ) K ≤ C) ∧
    (∃ K : Set (ℝ × ℝ), IsCompact K ∧ dimH K = 1 ∧ hausdorffMeasure 1 K = ⊤) := by
  sorry

end OMA.S_mo_260297
