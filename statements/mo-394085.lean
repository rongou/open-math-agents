import Mathlib.Analysis.PSeries

/-!
# Sobolev regularity threshold of the Gaussian Free Field under Weyl's law

Source: https://mathoverflow.net/questions/394085
Credit: @yhay81

For a bounded open domain `D ⊆ ℝ^d` (`d > 0`), the Gaussian Free Field (GFF) admits the
Karhunen-Loève expansion `h = ∑_{k ≥ 1} a_k λ_k^{-1/2} e_k`, where `(e_k, λ_k)` are the
Dirichlet Laplacian eigenpairs and `a_k` are i.i.d. standard Gaussians. Its expected squared
`H^{-s}(D)` norm is `𝔼[‖h‖_{H^{-s}}^2] = ∑_{k ≥ 1} λ_k^{-(1 + s)}`.

Under Weyl's law `c₁ k^{2/d} ≤ λ_k ≤ c₂ k^{2/d}` (`0 < c₁ ≤ c₂`), we prove that this series
converges if and only if `s > d / 2 - 1` (equivalently `1 - d / 2 > -s`, giving regularity
`H^{1/2 - ε}` in dimension `d = 1` and `H^{-ε} \ L²` in dimension `d = 2`).
-/

namespace OMA.S_mo_394085

/-- Under Weyl's law `c₁ (k + 1)^{2/d} ≤ lam (k + 1) ≤ c₂ (k + 1)^{2/d}` for `d > 0`,
the expected squared `H^{-s}` norm series `∑_{k ≥ 0} (lam (k + 1))^{-(1 + s)}` of the
Gaussian Free Field converges if and only if `s > d / 2 - 1`. -/
theorem main :
    ∀ (d c₁ c₂ s : ℝ) (lam : ℕ → ℝ),
      0 < d →
      0 < c₁ →
      0 < c₂ →
      (∀ k : ℕ, c₁ * ((k + 1 : ℕ) : ℝ) ^ (2 / d) ≤ lam (k + 1)) →
      (∀ k : ℕ, lam (k + 1) ≤ c₂ * ((k + 1 : ℕ) : ℝ) ^ (2 / d)) →
      (Summable (fun k : ℕ => (lam (k + 1)) ^ (-(1 + s))) ↔ d / 2 - 1 < s) := by
  sorry

end OMA.S_mo_394085
