import Mathlib

/-!
# Making a given simple path a geodesic for a compatible metric
Source: https://mathoverflow.net/questions/334968
The asker asks: given a metrizable topological space `X` and a simple path `γ : [0,1] → X`, can one
always put another metric on `X` such that the path is a geodesic?

The claim below answers this affirmatively, in the strongest reading: for every metrizable space `X`
and every injective continuous `γ : [0,1] → X` there is a metric on `X` inducing the SAME topology
for which `γ` is an isometric embedding of `[0,1]`, i.e. `d (γ s) (γ t) = |s - t|`, so `γ` is a
globally length minimising unit speed geodesic.
-/

namespace OMA.S_mo_334968

theorem main : ∀ (X : Type*) [t : TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (γ : C(unitInterval, X)), Function.Injective γ →
    ∃ m : MetricSpace X, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t ∧
      ∀ s r : unitInterval,
        @dist X m.toPseudoMetricSpace.toDist (γ s) (γ r) = |(s : ℝ) - (r : ℝ)| := by
  sorry

end OMA.S_mo_334968
