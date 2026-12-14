import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Strict monotonicity of the p-Laplacian vector field for p ≥ 2

Source: https://mathoverflow.net/questions/332041 (question body).

In studying the inhomogeneous Dirichlet problem for the `p`-Laplace operator
`-div(σ |∇u|^{p-2} ∇u) = f` and uniqueness / continuous dependence of weak solutions, the
fundamental structural property of the `p`-Laplacian flux `ξ ↦ ‖ξ‖^{p-2} ξ` for `p ≥ 2` is
strict monotonicity: `0 ≤ ⟪‖u‖^{p-2} • u - ‖v‖^{p-2} • v, u - v⟫`, with equality if and only
if `u = v`.
Here `H` is any real inner product space (`InnerProductSpace ℝ H`), `p : ℝ` satisfies `2 ≤ p`,
and `u, v : H`.

Credit: @yhay81

Not stated: continuous dependence on the boundary data `g ∈ W^{1,p}(Ω)` via the weak maximum
principle for the inhomogeneous Dirichlet problem on a bounded domain `Ω ⊂ ℝ²`.
-/

open scoped RealInnerProductSpace

namespace OMA.S_mo_332041

/-- For `p ≥ 2` and any vectors `u, v` in a real inner product space `H`, the `p`-Laplacian
vector field `ξ ↦ ‖ξ‖ ^ (p - 2) • ξ` is strictly monotone:
`0 ≤ ⟪‖u‖ ^ (p - 2) • u - ‖v‖ ^ (p - 2) • v, u - v⟫`, with equality iff `u = v`. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (p : ℝ), 2 ≤ p → ∀ (u v : H),
      0 ≤ ⟪‖u‖ ^ (p - 2) • u - ‖v‖ ^ (p - 2) • v, u - v⟫ ∧
      (⟪‖u‖ ^ (p - 2) • u - ‖v‖ ^ (p - 2) • v, u - v⟫ = 0 ↔ u = v) := by
  sorry

end OMA.S_mo_332041
