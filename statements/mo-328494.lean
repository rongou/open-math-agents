import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Sequence of continuous $\varepsilon$-isometries in Gromov–Hausdorff convergence

Source: https://mathoverflow.net/questions/328494
Credit: @marcusbuffett
-/

namespace OMA.S_mo_328494

open scoped BigOperators

open Filter
open scoped Topology

/-- For a compact Euclidean neighborhood retract, projecting the continuous
Euclidean approximations back to the retract preserves their uniform
closeness to the original maps. The retraction followed by the inverse
embedding is represented by a total map whose continuity is required only on U. -/
theorem main : ∀ {X : Type*} [MetricSpace X] [CompactSpace X]
    {Y : ℕ → Type*} [∀ k, MetricSpace (Y k)] [∀ k, CompactSpace (Y k)]
    {n : ℕ} {i : X → EuclideanSpace ℝ (Fin n)} (hi : Continuous i)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hiU : Set.range i ⊆ U)
    (r : EuclideanSpace ℝ (Fin n) → X) (hr : ContinuousOn r U)
    (hri : ∀ x, r (i x) = x)
    (f : ∀ k, Y k → X) (g : ∀ k, Y k → EuclideanSpace ℝ (Fin n))
    (hg : ∀ k, Continuous (g k))
    (hclose : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ x, dist (g k x) (i (f k x)) < ε),
    (∀ᶠ k in atTop, Set.range (g k) ⊆ U ∧ Continuous (r ∘ g k)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ x, dist (r (g k x)) (f k x) < ε := by
  sorry

end OMA.S_mo_328494
