import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Uniform positive Ricci lower bound on Lie groups with left-invariant positive curvature

Source: https://mathoverflow.net/questions/279903
Credit: @yhay81

The question asks whether a Lie group `G` with a left-invariant Riemannian
metric of positive sectional curvature necessarily satisfies a uniform positive
lower bound `Ric ≥ k > 0` (as required by Bonnet-Myers to force compactness),
rather than curvature approaching `0` at infinity as on a paraboloid.

As noted in the comments, positive sectional curvature implies `Ric_e(v, v) > 0`
for every nonzero tangent vector `v ∈ T_e G`. By compactness of the unit sphere
in the finite-dimensional Lie algebra `T_e G`, `Ric_e` attains a strictly
positive minimum `k > 0` on unit vectors, so `Ric_e(v, v) ≥ k ‖v‖²` for all
`v ∈ T_e G`. By left-invariance of the metric, the same uniform constant
`k > 0` holds at every point `g ∈ G`.
-/

namespace OMA.S_mo_279903

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [Nontrivial E]
      (Ric : E →ₗ[ℝ] E →ₗ[ℝ] ℝ),
      Continuous (fun v : E => Ric v v) →
      (∀ v : E, v ≠ 0 → 0 < Ric v v) →
      ∃ k : ℝ, 0 < k ∧
        (∀ v : E, k * ‖v‖ ^ 2 ≤ Ric v v) ∧
        (∀ (G : Type) (dL_inv : G → E → E),
          (∀ g v, ‖dL_inv g v‖ = ‖v‖) →
          ∀ g v, k * ‖v‖ ^ 2 ≤ Ric (dL_inv g v) (dL_inv g v)) := by
  sorry

end OMA.S_mo_279903
