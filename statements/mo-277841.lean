import Mathlib

/-! # Second-Order Taylor Expansion of Wasserstein Metric and Related Metrics
Source: https://mathoverflow.net/questions/277841

Without parameter regularity there is a family of compactly supported laws
with densities whose distance to the base law is discontinuous for any distance
separating the two laws in the family (in particular Wasserstein, Dudley, and
characteristic-kernel MMD). One real parameter suffices.
-/

open MeasureTheory Filter Asymptotics
open scoped Topology

namespace OMA.S_mo_277841

theorem main :
    ∃ P : ℝ → Measure ℝ,
      (∀ t, IsProbabilityMeasure (P t) ∧ (P t).AbsolutelyContinuous volume ∧
        P t (Set.Icc (0 : ℝ) 3)ᶜ = 0) ∧ P 1 ≠ P 0 ∧
      ∀ D : Measure ℝ → Measure ℝ → ℝ,
        D (P 0) (P 0) = 0 → D (P 1) (P 0) ≠ 0 →
        ¬ ContinuousAt (fun t : ℝ => D (P t) (P 0)) 0 ∧
        ¬ ∃ a b : ℝ,
          (fun t : ℝ => D (P t) (P 0) - D (P 0) (P 0) - (a * t + b * t ^ 2))
            =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ 2) := by
  sorry

end OMA.S_mo_277841
