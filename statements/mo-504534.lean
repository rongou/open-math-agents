import Mathlib

/-!
# Continuity of perimeter of sets

Source: https://mathoverflow.net/questions/504534
Credit: @marcusbuffett
-/

namespace OMA.S_mo_504534

open scoped BigOperators

/-- The inner layer specified in the question has two boundary points for each
endpoint of a smooth bounded interval. In one dimension, perimeter is counting
measure of the boundary for these finite unions of intervals. -/
theorem main :
    ∃ a b : ℝ, a < b ∧
      ¬ Filter.Tendsto
        (fun r : ℝ ↦ (Set.ncard (frontier {x ∈ Set.Ioo a b |
          0 < Metric.infDist x (frontier (Set.Ioo a b)) ∧
          Metric.infDist x (frontier (Set.Ioo a b)) < r}) : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Set.ncard (frontier (Set.Ioo a b)) : ℝ)) := by sorry

end OMA.S_mo_504534
