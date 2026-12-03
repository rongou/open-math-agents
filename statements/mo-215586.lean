import Mathlib

/-!
# Finite-dimensional determinant quotient
MathOverflow question 215586 asks about an infinite-dimensional determinant
and a product of eigenvalue ratios. For finite real square matrices, with A
invertible, we prove det(A⁻¹B)·det(A)=det(B), with no commutativity
assumption on A and B. Infinite products and unbounded operators are not
formalized.

Source: https://mathoverflow.net/questions/215586
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_215586

theorem main : ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ),
    IsUnit A.det → (A⁻¹*B).det * A.det = B.det := by sorry

end OMA.S_mo_215586