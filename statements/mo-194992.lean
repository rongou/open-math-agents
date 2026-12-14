import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Adapted

open MeasureTheory
open scoped NNReal

namespace OMA.S_mo_194992

/-- A real-valued process `N` is the elementary stochastic integral of a locally simple
`ℱ 0`-partitioned process `H` with respect to `M` when, on each `ℱ 0`-measurable fiber, `H` is
piecewise constant on finitely many half-open intervals `(τ j ω, τ (j + 1) ω]` and `N` is given
by the corresponding finite Itô sum
`∑ j < m ω, c j ω * (M (min t (τ (j + 1) ω)) ω - M (min t (τ j ω)) ω)`. -/
def IsElementaryStochasticIntegral {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 m₀) (H M N : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ (m : Ω → ℕ) (τ : ℕ → Ω → ℝ≥0) (c : ℕ → Ω → ℝ),
    Measurable[ℱ 0] m ∧
    (∀ j, Measurable[ℱ 0] (τ j)) ∧
    (∀ j, Measurable[ℱ 0] (c j)) ∧
    (∀ ω, τ 0 ω = 0) ∧
    (∀ ω j, τ j ω ≤ τ (j + 1) ω) ∧
    (∀ t ω, H t ω = ∑ j ∈ Finset.range (m ω),
      if τ j ω < t ∧ t ≤ τ (j + 1) ω then c j ω else 0) ∧
    (∀ t ω, N t ω = ∑ j ∈ Finset.range (m ω),
      c j ω * (M (min t (τ (j + 1) ω)) ω - M (min t (τ j ω)) ω))

/-- **MathOverflow 194992** (*Question about the stochastic integral of martingales*):
The stochastic integral of a bounded progressively measurable process `H` with respect to a
continuous real-valued martingale `M` need not be a martingale.

Explicitly, there exists a filtered probability space `(Ω, ℱ, P)`, a continuous martingale `M`,
and a uniformly bounded progressively measurable process `H` whose elementary stochastic integral
`N = ∫₀^· H_u dM_u` is continuous yet fails to be a martingale. -/
theorem main :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 m₀) (M H N : ℝ≥0 → Ω → ℝ),
      Martingale M ℱ P ∧
      (∀ ω, Continuous (fun t => M t ω)) ∧
      IsProgressive ℱ H ∧
      (∃ C : ℝ, ∀ t ω, |H t ω| ≤ C) ∧
      (∀ ω, Continuous (fun t => N t ω)) ∧
      IsElementaryStochasticIntegral ℱ H M N ∧
      ¬ Martingale N ℱ P := by
  sorry

end OMA.S_mo_194992
