import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Resolvent-level cancellation for the covariant Laplacian on `𝕋²`

Source: https://mathoverflow.net/questions/507110
Credit: @yhay81

For a covariant Laplacian `H_A = d_A^* d_A + m` (`m > 0`) on the flat 2-torus `𝕋²` with
Coulomb-gauge `U(1)`-connection `A = i a`, the second-order Born/resolvent expansion
`R_A(λ) - R_0(λ) = -R_0 V R_0 + R_0 V R_0 V R_A` (`V = -2 i a · ∇ + |a|²`) exhibits two
leading `O((m + λ)⁻¹)` trace divergences whose radial momentum integrals cancel identically.

We formalize both resolvent-level mechanisms directly:
1. Exact radial integral cancellation: for every `M > 0` (`M = m + λ`),
   `∫_{0}^{R} (1/(s + M)² - 2s/(s + M)³) ds = R / (R + M)²` for all `R ≥ 0`, and hence
   the improper integral tends to `0` as `R → ∞`.
2. Symmetrized Fourier-mode resolvent identity for a constant connection `A = i a`:
   averaging modes `k` and `-k` (with `X = |2πk|² + m + λ`, `b = 4πk · a`, `c = |a|²`) yields
   `(1/2) * (1/(X + b + c) + 1/(X - b + c)) - 1/X = (b² - c(X + c)) / (X ((X + c)² - b²))`,
   exhibiting `O(X⁻²)` decay.
-/

namespace OMA.S_mo_507110

/-- Resolvent-level cancellation of the leading `O(M⁻¹)` radial trace divergence and
symmetrized Fourier-mode resolvent difference identity on `𝕋²`. -/
theorem main :
    (∀ M : ℝ, 0 < M →
      (∀ R : ℝ, 0 ≤ R →
        ∫ s in (0 : ℝ)..R, (1 / (s + M) ^ 2 - 2 * s / (s + M) ^ 3) = R / (R + M) ^ 2) ∧
      Filter.Tendsto
        (fun R : ℝ => ∫ s in (0 : ℝ)..R, (1 / (s + M) ^ 2 - 2 * s / (s + M) ^ 3))
        Filter.atTop (nhds 0)) ∧
    (∀ X b c : ℝ, X ≠ 0 → X + b + c ≠ 0 → X - b + c ≠ 0 →
      (1 / 2 : ℝ) * (1 / (X + b + c) + 1 / (X - b + c)) - 1 / X =
        (b ^ 2 - c * (X + c)) / (X * ((X + c) ^ 2 - b ^ 2))) := by
  sorry

end OMA.S_mo_507110
