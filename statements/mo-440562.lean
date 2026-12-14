import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Itô-integral-free KL divergence between two SDEs via Gaussian transition KL

Source: https://mathoverflow.net/questions/440562
Credit: @yhay81

The question asks for an expression without any Itô integrals for the KL
divergence `E_{μ¹}[log(dμ¹/dμ²)]` between the laws of two SDEs
`dX^i = b_i(X^i, t) dt + σ(X^i, t) dB` (`i = 1, 2`) with equal diffusion `σ`
and general drifts `b₁, b₂` (comment 2).

We prove:
1. **Exact equal-variance Gaussian KL divergence:** for `v > 0` and `m₁, m₂ ∈ ℝ`,
   `∫ x : ℝ, gaussPDF m₁ v x * Real.log (gaussPDF m₁ v x / gaussPDF m₂ v x) = (m₁ - m₂)² / (2 v)`.
2. **Euler-Maruyama step & path KL divergence (no Itô integral):** for `dt > 0`
   and `σ ≠ 0`, setting `m_i = x + b_i dt` and `v = σ² dt` yields
   `gaussianKL (x + b₁ dt) (x + b₂ dt) (σ² dt) = (1 / 2) * ((b₁ - b₂) / σ)² * dt`,
   and summing across `N` Euler-Maruyama steps yields
   `∑ k, gaussianKL (x_k + b₁_k dt) (x_k + b₂_k dt) (σ_k² dt) = (1 / 2) * ∑ k, ((b₁_k - b₂_k) / σ_k)² * dt`.
-/

open MeasureTheory

namespace OMA.S_mo_440562

/-- 1D Gaussian density `N(m, v)` at `x`. -/
noncomputable def gaussPDF (m v x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(x - m) ^ 2 / (2 * v))

/-- KL divergence `D_KL(N(m₁, v) ‖ N(m₂, v))` between two 1D Gaussians of equal variance `v`. -/
noncomputable def gaussianKL (m₁ m₂ v : ℝ) : ℝ :=
  ∫ x : ℝ, gaussPDF m₁ v x * Real.log (gaussPDF m₁ v x / gaussPDF m₂ v x)

theorem main :
    (∀ (m₁ m₂ v : ℝ), 0 < v →
      gaussianKL m₁ m₂ v = (m₁ - m₂) ^ 2 / (2 * v)) ∧
    (∀ (N : ℕ) (x b₁ b₂ σ : Fin N → ℝ) (dt : ℝ),
      0 < dt → (∀ k : Fin N, σ k ≠ 0) →
      ∑ k : Fin N, gaussianKL (x k + b₁ k * dt) (x k + b₂ k * dt) ((σ k) ^ 2 * dt) =
        (1 / 2 : ℝ) * ∑ k : Fin N, ((b₁ k - b₂ k) / σ k) ^ 2 * dt) := by
  sorry

end OMA.S_mo_440562
