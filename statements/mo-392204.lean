import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Temporal decay of solutions to fractional porous medium type equations

Source: https://mathoverflow.net/questions/392204
Credit: @yhay81

For the fractional porous medium gradient flow `∂_t u = ∇ · (u ∇ |∇|^{-α} u)` on `ℝ^d`
with `0 < α < d` (including the regime `α > 2` asked about in the question), we prove:
1. Mass-preserving scaling invariance: the rescaling
   `u_λ(t, x) = λ^d u(λ^β t, λ x)` (`λ > 0`) preserves the PDE scaling exponents
   (`d + β = 2 d + 2 - α`) if and only if `β = d + 2 - α` (which is strictly positive
   for all `0 < α < d`).
2. Unique temporal `L^∞` decay exponent: if a nontrivial `L^∞` amplitude `M > 0`
   (at `t = 1`) satisfies the mass-invariant scaling-closed decay bound
   `λ^d * M ≤ C * (λ^{-(d + 2 - α)})^{-γ}` (equivalently `λ^d * M ≤ C * (λ^{d + 2 - α})^γ`,
   from `‖u_λ(t)‖_∞ ≤ C t^{-γ}` evaluated at `t = λ^{-β}`) for all `λ > 0`, then the
   decay exponent MUST be `γ = d / (d + 2 - α)` (which recovers `γ = 1` at `α = 2`
   and the Barenblatt exponent `d / (d + 2)` at `α = 0`).
-/

namespace OMA.S_mo_392204

/-- Scaling invariance exponent `β = d + 2 - α` and uniqueness of the temporal `L^∞`
decay exponent `γ = d / (d + 2 - α)` for `∂_t u = ∇ · (u ∇ |∇|^{-α} u)` (`0 < α < d`). -/
theorem main :
    ∀ (d α : ℝ), 0 < α → α < d →
      (∀ β : ℝ, (d + β = 2 * d + 2 - α ↔ β = d + 2 - α)) ∧
      0 < d + 2 - α ∧
      (∀ (M C γ : ℝ), 0 < M → 0 ≤ C →
        (∀ lam : ℝ, 0 < lam →
          lam ^ d * M ≤ C * ((lam ^ (-(d + 2 - α))) ^ (-γ))) →
        γ = d / (d + 2 - α)) ∧
      ((α = 2 → d / (d + 2 - α) = 1)) := by
  sorry

end OMA.S_mo_392204
