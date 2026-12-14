import Mathlib

/-!
# The Huisken entropy of the round `k`-sphere tends to `√2`

Source: https://arxiv.org/abs/2305.17272, Section 5.2 (Fixed points of the flow), the
sentence after the formula for the Huisken functional of the sphere (S. B. Angenent,
"Dynamics of Convex Mean Curvature Flow")

The Huisken functional of the round sphere `Sᵏ` of radius `√(2k)` is
`λₖ = √(4π) (k / (2e))^(k/2) Γ((k + 1)/2)⁻¹`, and the paper states that, by Stirling's
approximation, `λₖ → √2` as `k → ∞`. This file states that limit for the explicit sequence
`λₖ`, with `Real.Gamma` for `Γ`, `Real.exp 1` for `e`, the real power `(k/(2e))^(k/2)`, and
`k` running through the natural numbers.

Credit: @yhay81

Not stated: the computation of the Huisken functional of the sphere itself, and the
monotonicity `λ(Sᵏ) > λ(Sᵏ⁺¹)` the paper derives from the flow.
-/

namespace OMA.S_arxiv_2305_17272

theorem main : Filter.Tendsto
    (fun k : ℕ => √(4 * Real.pi) * ((k : ℝ) / (2 * Real.exp 1)) ^ ((k : ℝ) / 2) /
      Real.Gamma (((k : ℝ) + 1) / 2))
    Filter.atTop (nhds (√2)) := by
  sorry

end OMA.S_arxiv_2305_17272
