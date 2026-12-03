import Mathlib

/-!
# Well-definedness of the function Phi on a primary Hopf surface of class 1

Source: https://arxiv.org/abs/1905.13114, Section 1, equation (1.2) (Gregory Edwards, "The Chern-Ricci
flow on primary Hopf surfaces")

Let α, β be complex numbers with 1 < |α| ≤ |β| and put k₁ = log|α| / (log|α| + log|β|),
k₂ = log|β| / (log|α| + log|β|). The paper defines Φ(z) for z ∈ ℂ² ∖ {0} by the relation
|z₁|² Φ^(-2 k₁) + |z₂|² Φ^(-2 k₂) = 1 and observes (inline, not as a numbered lemma) that the
left side is continuous and strictly decreasing in Φ > 0, from ∞ to 0, so Φ is uniquely determined.
This file states exactly that well-definedness: for every nonzero z there is a unique s > 0 solving
the equation (real powers via `Real.rpow`). The paper's Chern-Ricci flow results and conjecture
are not stated here.
-/

namespace OMA.S_arxiv_1905_13114

/-- The exponent `k₁ = log|α| / (log|α| + log|β|)`. -/
noncomputable def k₁ (α β : ℂ) : ℝ := Real.log ‖α‖ / (Real.log ‖α‖ + Real.log ‖β‖)

/-- The exponent `k₂ = log|β| / (log|α| + log|β|)`. -/
noncomputable def k₂ (α β : ℂ) : ℝ := Real.log ‖β‖ / (Real.log ‖α‖ + Real.log ‖β‖)

theorem main : ∀ (α β : ℂ), 1 < ‖α‖ → ‖α‖ ≤ ‖β‖ → ∀ z : ℂ × ℂ, z ≠ 0 →
    ∃! s : ℝ, 0 < s ∧
      ‖z.1‖ ^ 2 * s ^ (-2 * k₁ α β) + ‖z.2‖ ^ 2 * s ^ (-2 * k₂ α β) = 1 := by
  sorry

end OMA.S_arxiv_1905_13114
