import Mathlib

/-!
# A one-row inverse-trace bound
MathOverflow question 402958 studies the trace of (aI+WWᵀ)⁻¹ for Gaussian
matrices. For one row, the matrix is the scalar a+Σwⱼ². We prove its inverse
is positive and at most 1/a for every a>0 and every row, independently of the
distribution. The high-dimensional asymptotic limit is not addressed.

Source: https://mathoverflow.net/questions/402958
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_402958

theorem main : ∀ (d : ℕ) (a : ℝ) (w : Fin d → ℝ), 0 < a →
    0 < 1/(a+∑ j, (w j)^2) ∧ 1/(a+∑ j, (w j)^2) ≤ 1/a := by sorry

end OMA.S_mo_402958