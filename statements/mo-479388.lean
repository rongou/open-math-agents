import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Derivation properties of asymptotic approximation ratios and convergence of bounded-variation sequences

Source: https://mathoverflow.net/questions/479388 (question body).

In discussing the differential field `(D, ∂)` of d.c.e. reals, the question recalls that d.c.e.
approximations are sequences `(α_s)` of bounded total variation (`∑_i |α_i - α_{i+1}| < ∞`)
converging to `α`, and defines the derivation `∂ α = lim_{s → ∞} (α - α_s) / (Ω - Ω_s)` relative
to a reference approximation `(Ω_s) → Ω`.

This formalization states two foundational analytical facts behind this construction:
1. For any reference sequence `Ω_s` and value `Ω`, the asymptotic ratio limit
   `lim_{s → ∞} (α - α_s) / (Ω - Ω_s)` satisfies linearity, the Leibniz product rule
   `∂(α * β) = α * ∂(β) + ∂(α) * β`, and vanishes on constant sequences.
2. Every real sequence `(α_s)` with summable increments `Summable (fun i => |α_s i - α_s (i + 1)|)`
   converges to a real limit.

Credit: @yhay81

Not stated here: the main question on whether the differential field of d.c.e. reals can be
construed as a field of functions on non-random d.c.e. reals satisfying the chain rule, and
computability/Chaitin's `Ω` specifics.
-/

namespace OMA.S_mo_479388

open Filter Topology

/-- The asymptotic ratio limit `∂(α) = lim (α - α_s) / (Ω - Ω_s)` is linear, satisfies the
Leibniz product rule, and vanishes on constants; moreover every real sequence with summable
adjacent differences converges. -/
theorem main :
    (∀ (Ωs αs βs : ℕ → ℝ) (Ω α β dα dβ : ℝ),
      Tendsto αs atTop (𝓝 α) →
      Tendsto βs atTop (𝓝 β) →
      Tendsto (fun s => (α - αs s) / (Ω - Ωs s)) atTop (𝓝 dα) →
      Tendsto (fun s => (β - βs s) / (Ω - Ωs s)) atTop (𝓝 dβ) →
      (∀ c : ℝ,
        Tendsto (fun s => ((c * α + β) - (c * αs s + βs s)) / (Ω - Ωs s)) atTop
          (𝓝 (c * dα + dβ))) ∧
      Tendsto (fun s => (α * β - αs s * βs s) / (Ω - Ωs s)) atTop (𝓝 (α * dβ + dα * β)) ∧
      (∀ c : ℝ, Tendsto (fun s => (c - c) / (Ω - Ωs s)) atTop (𝓝 0))) ∧
    (∀ αs : ℕ → ℝ, Summable (fun i : ℕ => |αs i - αs (i + 1)|) →
      ∃ α : ℝ, Tendsto αs atTop (𝓝 α)) := by
  sorry

end OMA.S_mo_479388
