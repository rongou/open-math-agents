import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_214942

/-- https://mathoverflow.net/questions/214942
At every positive time, the one-dimensional Euclidean heat kernel decays
faster than any polynomial as |x| tends to infinity. This treats the explicit
Gaussian example; it does not characterize kernels on general manifolds or
assert derivative estimates.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ t : ℝ, 0 < t → ∀ m : ℕ,
    Tendsto (fun x : ℝ => |x| ^ m *
      (Real.exp (-x ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t)))
      (cocompact ℝ) (𝓝 0) := by
  sorry

end OMA.S_mo_214942