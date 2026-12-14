import Mathlib

namespace OMA.S_mo_70986

/-- Radially symmetric exact solution to the 2D free boundary problem
`Δ u = 1 - δ₀` in `B(0, R)` with `u = |∇ u| = 0` on `∂ B(0, R)`:
there exist a radius `R > 0` and functions `u, u', u'' : ℝ → ℝ` such that
for all `r > 0`, `u'` and `u''` are the first and second derivatives of `u` at `r`,
the 2D radial Laplacian satisfies `u'' r + u' r / r = 1`, the free boundary conditions
`u R = 0` and `u' R = 0` hold, and the flux at the origin satisfies
`2 π r u'(r) → -1` as `r → 0⁺`. -/
theorem main :
    ∃ (R : ℝ) (u u' u'' : ℝ → ℝ),
      0 < R ∧
      (∀ r : ℝ, 0 < r → HasDerivAt u (u' r) r) ∧
      (∀ r : ℝ, 0 < r → HasDerivAt u' (u'' r) r) ∧
      (∀ r : ℝ, 0 < r → u'' r + u' r / r = 1) ∧
      u R = 0 ∧
      u' R = 0 ∧
      Filter.Tendsto (fun r => 2 * Real.pi * r * u' r)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
  sorry

end OMA.S_mo_70986
