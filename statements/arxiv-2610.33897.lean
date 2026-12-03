import Mathlib

/-!
# Attainment under a uniform occupation-tail condition

Abderrahman Skiredj and Ismail Berrada,
*Persistent occupation and critical marked sums on branching random walks*,
Proposition C.3 and condition (C.1).
https://arxiv.org/abs/2610.33897

A fixed surviving realization is represented by its compact space of infinite
rays and the position of each vertex on each ray. The level scores count the
visits to the level and divide by its square. If the probability of any
late score below the optimal liminf minus epsilon tends uniformly to zero,
some ray has liminf equal to the optimal value.
-/

namespace OMA.S_arxiv_2610_33897

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable def occupation {Ray : Type*} (position : Ray → ℕ → ℤ) (k : ℕ)
    (ξ : Ray) : ℝ≥0∞ :=
  (∑' n, if position ξ n = (k : ℤ) then 1 else 0) / (k : ℝ≥0∞) ^ 2

noncomputable def optimum {Ray : Type*} (position : Ray → ℕ → ℤ) : ℝ≥0∞ :=
  ⨆ ξ, liminf (fun k => occupation position k ξ) atTop

theorem main : ∀ {Ray : Type*} [TopologicalSpace Ray] [CompactSpace Ray]
    [MeasurableSpace Ray] [BorelSpace Ray] (position : Ray → ℕ → ℤ),
    (∀ k > 0, Continuous (occupation position k)) →
    ∀ (ν : ℕ → ProbabilityMeasure Ray),
    (∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun K : ℕ => ⨆ m, (ν m : Measure Ray)
        {ξ | ∃ k ≥ K, occupation position k ξ < optimum position - ε})
        atTop (𝓝 0)) →
    ∃ ξ, liminf (fun k => occupation position k ξ) atTop = optimum position := by
  sorry

end OMA.S_arxiv_2610_33897
