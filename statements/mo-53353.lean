import Mathlib

namespace OMA.S_mo_53353

/-- MathOverflow 53353 (Proving `∫_0^∞ (sin x / x) dx = π / 2` via test functions):
For every `t > 0`, the damped Dirichlet integral against the test function
`x ↦ exp (-t * x)` satisfies
`∫ x in Set.Ioi (0 : ℝ), (Real.sin x / x) * Real.exp (-t * x) = Real.pi / 2 - Real.arctan t`,
and consequently tends to `Real.pi / 2` as `t → 0⁺`. -/
theorem main :
    (∀ t : ℝ, 0 < t →
      ∫ x in Set.Ioi (0 : ℝ), (Real.sin x / x) * Real.exp (-t * x) =
        Real.pi / 2 - Real.arctan t) ∧
    Filter.Tendsto
      (fun t : ℝ => ∫ x in Set.Ioi (0 : ℝ), (Real.sin x / x) * Real.exp (-t * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
  sorry

end OMA.S_mo_53353
