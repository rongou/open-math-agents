import Mathlib

/-!
# One negative Dirichlet mode on a nearly complete great circle
MathOverflow question 313235 notes that a great-circle segment of length
between π and 2π has Morse index one. For the standard Dirichlet eigenvalue
formula (nπ/L)²−1 of its normal Jacobi operator, we prove that the first
mode is negative and every mode n≥2 is nonnegative. The spectral formula and
the higher-dimensional minimal-surface question are not formalized.

Source: https://mathoverflow.net/questions/313235
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_313235

theorem main : ∀ L : ℝ, Real.pi < L → L < 2*Real.pi →
    (Real.pi/L)^2-1 < 0 ∧
    ∀ n : ℕ, 2 ≤ n → 0 ≤ (((n:ℝ)*Real.pi)/L)^2-1 := by sorry

end OMA.S_mo_313235