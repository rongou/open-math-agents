import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Monge–Ampère operator: openness of `{u_k > v}` vs `{u > v}` for semicontinuous functions

Source: https://mathoverflow.net/questions/110633
Credit: @yhay81

In Bedford–Taylor's proof of locality of `(dd^c max(u, v))^n` on a fine-open set `O = {u > v}`
for bounded plurisubharmonic (hence upper semicontinuous) functions `u, v`, one approximates `u`
from above by a decreasing sequence of smooth (hence continuous / lower semicontinuous)
functions `u_k` and passes to `O_k = {u_k > v}`. The question asks why the approximation
sequence `u_k` is needed rather than working directly on `O = {u > v}`.

We formalize the topological mechanism behind the answer:
1. **Openness for smooth/lsc approximations:** On any topological space `X`, if `u : X → ℝ` is
   lower semicontinuous (in particular continuous) and `v : X → ℝ` is upper semicontinuous, then
   `{x : X | v x < u x}` is open, and `max (u x) (v x) = u x` on this open set.
2. **Intersection over decreasing approximations:** If `u_k : ℕ → X → ℝ` is a sequence of
   continuous functions with `u x ≤ u_k x` for all `k` and `v` is upper semicontinuous, then
   each `O_k = {x | v x < u_k x}` is open and `{x | v x < u x} ⊆ ⋂ k, O_k`.
3. **Failure of openness for general usc functions:** On `ℝ`, there exist upper semicontinuous
   functions `u, v : ℝ → ℝ` (namely `u = Set.indicator {0} 1` and `v = 0`) such that
   `{x : ℝ | v x < u x}` is not open.
-/

namespace OMA.S_mo_110633

theorem main :
    (∀ (X : Type) [TopologicalSpace X] (u v : X → ℝ),
      LowerSemicontinuous u →
      UpperSemicontinuous v →
      IsOpen {x : X | v x < u x} ∧
      ∀ x ∈ {x : X | v x < u x}, max (u x) (v x) = u x) ∧
    (∀ (X : Type) [TopologicalSpace X] (u v : X → ℝ) (u_k : ℕ → X → ℝ),
      (∀ k : ℕ, Continuous (u_k k)) →
      UpperSemicontinuous v →
      (∀ k : ℕ, ∀ x : X, u x ≤ u_k k x) →
      (∀ k : ℕ, IsOpen {x : X | v x < u_k k x}) ∧
      {x : X | v x < u x} ⊆ ⋂ k : ℕ, {x : X | v x < u_k k x}) ∧
    (∃ u v : ℝ → ℝ,
      UpperSemicontinuous u ∧
      UpperSemicontinuous v ∧
      ¬ IsOpen {x : ℝ | v x < u x}) := by
  sorry

end OMA.S_mo_110633
