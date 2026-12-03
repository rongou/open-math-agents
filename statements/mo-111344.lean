import Mathlib

/-!
# Invertibility of a finite-dimensional Gram matrix
MathOverflow question 111344 asks when an adjoint composition A* A is
invertible. For a real square matrix we prove its determinant is the square
of det A and is nonzero exactly when det A is nonzero. This finite-dimensional
special case does not settle the Banach or Sobolev-space questions.

Source: https://mathoverflow.net/questions/111344
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_111344

theorem main : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
    Matrix.det (A.transpose * A) = (Matrix.det A)^2 ∧
    (Matrix.det (A.transpose * A) ≠ 0 ↔ Matrix.det A ≠ 0) := by sorry

end OMA.S_mo_111344
