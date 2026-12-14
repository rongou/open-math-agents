import Mathlib

/-!
# equivalence of topologies defined on $M_1$(a subspace of bounded measures on $\mathbb{R}$)

Source: https://mathoverflow.net/questions/154874
Credit: @marcusbuffett
-/

namespace OMA.S_mo_154874

open scoped BigOperators

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

/-- The probabilities on the real line whose first absolute moment is finite. -/
abbrev P₁ := { μ : ProbabilityMeasure ℝ // Integrable (fun x : ℝ => |x|) μ.val }

/-- Multiplying a bounded continuous function by this weight gives exactly the
continuous test functions of the question. -/
noncomputable def weight (x : ℝ) : ℝ := 1 + |x|

noncomputable def test (g : ℝ →ᵇ ℝ) (μ : P₁) : ℝ :=
  ∫ x, weight x * g x ∂(μ.val : Measure ℝ)

/-- The basic neighborhoods specify finitely many of these integrals. -/
noncomputable def momentTopology : TopologicalSpace P₁ :=
  ⨅ g : ℝ →ᵇ ℝ, TopologicalSpace.induced (test g) inferInstance

/-- This topology is first countable and its sequence limits are exactly the
limits against the specified continuous test functions. -/
theorem main : @FirstCountableTopology P₁ momentTopology ∧
    ∀ (μs : ℕ → P₁) (μ : P₁),
      Tendsto μs atTop (@nhds _ momentTopology μ) ↔
      ∀ g : ℝ →ᵇ ℝ, Tendsto (fun n => test g (μs n)) atTop (𝓝 (test g μ)) := by
  sorry

end OMA.S_mo_154874
