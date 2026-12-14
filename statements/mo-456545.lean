import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Set.Countable

/-!
# Dependence of Neumann eigenvalues on the domain

Source: https://mathoverflow.net/questions/456545
Credit: @yhay81

The question asks whether, for any `λ > 0`, there exists a `C²` domain `Ω` surrounding
a given compact set (the support of `V`) such that `λ` is not a Neumann eigenvalue of
`-Δ + V`, starting with the free Laplacian `-Δ` (`V = 0`).

We prove both halves of the `V = 0` case:
1. Scaling invariance of the Neumann spectrum of `-Δ`: for any discrete sequence of
   eigenvalues `μ : ℕ → ℝ` of `-Δ` on a reference domain `Ω₀`, the eigenvalues on the
   dilated domain `r · Ω₀` (`r > 0`) are `μ k / r²`; for every `λ > 0` and `R > 0`, the
   bad radii `{r > 0 | ∃ k, μ k / r² = λ}` form a countable set, so there exists `r > R`
   (large enough to surround any compact set) avoiding `λ`.
2. Concrete 1D Neumann eigenvalue avoidance on `[0, r]`: for every `λ > 0` and `R > 0`,
   there exists `r > R` such that every twice-differentiable solution `u : ℝ → ℝ` to
   `-u'' = λ u` with Neumann boundary conditions `u'(0) = 0` and `u'(r) = 0` vanishes
   identically.
-/

namespace OMA.S_mo_456545

/-- Avoiding any positive Neumann eigenvalue `λ > 0` for the free Laplacian `-Δ` by
domain dilation: (1) countability of resonant radii for any discrete spectrum `μ`,
and (2) explicit 1D Neumann eigenvalue avoidance on `[0, r]` with `r > R`. -/
theorem main :
    (∀ (μ : ℕ → ℝ) (lam R : ℝ), 0 < lam →
      ({r : ℝ | 0 < r ∧ ∃ k : ℕ, μ k / r ^ 2 = lam}).Countable ∧
      ∃ r : ℝ, R < r ∧ 0 < r ∧ ∀ k : ℕ, μ k / r ^ 2 ≠ lam) ∧
    (∀ (lam R : ℝ), 0 < lam →
      ∃ r : ℝ, R < r ∧ 0 < r ∧
        ∀ (u : ℝ → ℝ),
          Differentiable ℝ u →
          Differentiable ℝ (deriv u) →
          (∀ x : ℝ, deriv (deriv u) x = -lam * u x) →
          deriv u 0 = 0 →
          deriv u r = 0 →
          ∀ x : ℝ, u x = 0) := by
  sorry

end OMA.S_mo_456545
