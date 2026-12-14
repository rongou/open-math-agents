import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Basic

/-!
# Constructing Smoothing Operators for Weighted Sobolev Spaces for Nash-Moser Theorem

Source: https://mathoverflow.net/questions/485609
Credit: @yhay81

The Nash-Moser theorem requires a family of smoothing operators `S_θ` (`θ ≥ 1`) on a
scale of spaces `{X^s}_{s ≥ 0}` satisfying three estimates:
1. `‖S_θ u‖_{X^β} ≤ C θ^{(β - α)_+} ‖u‖_{X^α}` for all `α, β ≥ 0`,
2. `‖S_θ u - u‖_{X^β} ≤ C θ^{β - α} ‖u‖_{X^α}` for `0 ≤ β ≤ α` (here `α - β ≤ 1`),
3. `‖(d/dθ) S_θ u‖_{X^β} ≤ C θ^{β - α - 1} ‖u‖_{X^α}` (here for `β - α + 1 ≥ 0`).

On any spectral Hilbert scale with eigenvalues `λ : Fin N → ℝ` (`λ k ≥ 1`) and norm
`‖u‖_{X^s} = √(∑ k, λ_k^{2 s} u_k²)`, we prove that the explicit exponential smoothing
operator `(S_θ u)_k = exp(-λ_k / θ) u_k` (with θ-derivative
`((d/dθ) S_θ u)_k = (λ_k / θ²) exp(-λ_k / θ) u_k`) satisfies all three Nash-Moser
estimates with explicit constants independent of `N`, `λ`, `θ ≥ 1`, and `u`.
-/

namespace OMA.S_mo_485609

/-- Spectral Hilbert-scale norm `‖u‖_{X^s} = √(∑ k, λ_k^{2 s} u_k²)`. -/
noncomputable def scaleNorm {N : ℕ} (lam : Fin N → ℝ) (s : ℝ) (u : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ k : Fin N, (lam k) ^ (2 * s) * (u k) ^ 2)

/-- Explicit Nash-Moser smoothing constant `C(p) = (p / e)^p` for `p > 0` and `1` for `p ≤ 0`. -/
noncomputable def smoothConst (p : ℝ) : ℝ :=
  if p ≤ 0 then 1 else (p / Real.exp 1) ^ p

/-- All three Nash-Moser smoothing estimates for the spectral operator
`(S_θ u)_k = exp(-λ_k / θ) u_k` on a spectral Hilbert scale. -/
theorem main :
    ∀ {N : ℕ} (lam u : Fin N → ℝ) (θ α β : ℝ),
      (∀ k : Fin N, 1 ≤ lam k) →
      1 ≤ θ →
      0 ≤ α →
      0 ≤ β →
      (scaleNorm lam β (fun k => Real.exp (-(lam k / θ)) * u k) ≤
        smoothConst (β - α) * θ ^ (max (β - α) 0) * scaleNorm lam α u) ∧
      (β ≤ α → α - β ≤ 1 →
        scaleNorm lam β (fun k => Real.exp (-(lam k / θ)) * u k - u k) ≤
          θ ^ (β - α) * scaleNorm lam α u) ∧
      (0 ≤ β - α + 1 →
        scaleNorm lam β (fun k => (lam k / θ ^ 2) * Real.exp (-(lam k / θ)) * u k) ≤
          smoothConst (β - α + 1) * θ ^ (β - α - 1) * scaleNorm lam α u) := by
  sorry

end OMA.S_mo_485609
