import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_209900

/-- https://mathoverflow.net/questions/209900
If differentiable functions converge pointwise to |x|, their derivatives
cannot converge uniformly on any neighborhood of zero. This is a local cusp
obstruction to the requested uniform-derivative conclusion; it does not
assert Fourier convergence or Sobolev membership.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (F D : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
    (∀ n x, HasDerivAt (F n) (D n x) x) →
    (∀ x, Tendsto (fun n => F n x) atTop (𝓝 |x|)) →
    ¬ TendstoUniformlyOnFilter D g atTop (𝓝 (0 : ℝ)) := by
  sorry

end OMA.S_mo_209900