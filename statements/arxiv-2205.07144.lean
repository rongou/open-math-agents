import Mathlib

/-!
# Lower bound for a private Bernoulli mixture density

Mengchu Li, Thomas B. Berrett and Yi Yu,
*Network change point localisation under local differential privacy*,
Appendix A, Lemma 7.
https://arxiv.org/abs/2205.07144

At a fixed output and conditioning history, q₀ and q₁ are the local
mechanism densities given inputs zero and one. The likelihood-ratio bounds
are written without division, so they also cover a zero baseline density.
-/

namespace OMA.S_arxiv_2205_07144

theorem main : ∀ (α ρ q₀ q₁ : ℝ),
    0 ≤ α → α ≤ 1 → 0 ≤ ρ → ρ ≤ 1 → α * ρ ≤ 1 / 2 → 0 ≤ q₀ →
    Real.exp (-α) * q₀ ≤ q₁ → q₁ ≤ Real.exp α * q₀ →
    (q₁ - q₀) * ρ / 2 + q₀ ≥ q₀ / 2 := by
  sorry

end OMA.S_arxiv_2205_07144
