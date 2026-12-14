import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Homotopy.Contractible

/-!
# Contractibility of the infinite-dimensional unit sphere

Source: https://mathoverflow.net/questions/464419 (comment by Dan Petersen on the unanswered question).
Credit: @yhay81

In the discussion of the question, Dan Petersen remarks that the infinite-dimensional sphere
$S^\infty$ is contractible. Here $S^\infty$ is modeled as the unit sphere
`Metric.sphere (0 : lp (fun _ : ℕ => ℝ) 2) 1` in the real Hilbert space $\ell^2(\mathbb{N})$,
and contractibility is stated using Mathlib's `ContractibleSpace`.

Not stated here: the question's main queries about whether $QX$ is homotopic to
$(\Omega^\infty \circ \Sigma^\infty) X$ for a based CW complex $X$ or whether
$(\Omega^\infty \circ \Sigma^\infty) X$ is an infinite loop space.
-/

namespace OMA.S_mo_464419

/-- The unit sphere in the real Hilbert space `ℓ²(ℕ)` is contractible. -/
theorem main : ContractibleSpace (Metric.sphere (0 : lp (fun _ : ℕ => ℝ) 2) 1) := by
  sorry

end OMA.S_mo_464419
