import Mathlib

/-!
# Exact recovery of algebraic singularity parameters

Francisco M. Fernández and Javier Garcia, *On the Majorana solution to the
Thomas-Fermi equation*, Section 3, equations (11), (13), and (14).
https://arxiv.org/abs/2105.02686

The Taylor coefficient recurrence for the algebraic model determines its
singularity location and exponent from three consecutive coefficients.
The common denominator is nonzero whenever the two earlier coefficients are nonzero.
-/

namespace OMA.S_arxiv_2105_02686

theorem main : ∀ (f : ℕ → ℝ) (x₀ ν : ℝ), x₀ ≠ 0 →
    (∀ k : ℕ, x₀ * ((k : ℝ) + 1) * f (k + 1) + ν * f k = k * f k) →
    ∀ (n : ℕ), 1 ≤ n → f n ≠ 0 → f (n - 1) ≠ 0 →
    let D := ((n : ℝ) + 1) * f (n + 1) * f (n - 1) - n * (f n)^2
    x₀ = f n * f (n - 1) / D ∧
    ν = ((((n : ℝ)^2 - 1) * f (n + 1) * f (n - 1)) - (n : ℝ)^2 * (f n)^2) / D := by
  sorry

end OMA.S_arxiv_2105_02686
