import Mathlib

namespace OMA.S_mo_478366

/-- On the round sphere of constant sectional curvature `c > 0` (radius `R = 1 / √c`)
in `ℝ^(n+1)`, every point `p` on the sphere has spherical distance at most `π / (2 * √c)`
from any great circle (closed geodesic) spanned by orthonormal vectors `u, v`. -/
theorem main :
    ∀ (n : ℕ) (c : ℝ), 0 < c →
    ∀ (u v p : EuclideanSpace ℝ (Fin (n + 1))),
    ‖u‖ = 1 → ‖v‖ = 1 → @inner ℝ _ _ u v = 0 →
    ‖p‖ = (Real.sqrt c)⁻¹ →
    ∃ t : ℝ,
      let R := (Real.sqrt c)⁻¹
      let q := R • (Real.cos t • u + Real.sin t • v)
      ‖q‖ = R ∧ R * Real.arccos (@inner ℝ _ _ p q / R ^ 2) ≤ Real.pi / (2 * Real.sqrt c) := by
  sorry

end OMA.S_mo_478366
