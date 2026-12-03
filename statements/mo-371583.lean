import Mathlib

/-!
Source: https://mathoverflow.net/questions/371583
Formalization: AI-generated with Codex, submitted by @Genbox.

For finite real symmetric matrices A and B with inverse C = B⁻¹, the matrix C A is self-adjoint for the bilinear form with matrix B: (CA)ᵀ B = B(CA). When B is positive definite, this is the weighted inner product mentioned in the question. The infinite-dimensional spectral theorem is not formalized.
-/
namespace OMA.S_mo_371583

theorem main : ∀ (n : ℕ) (A B C : Matrix (Fin n) (Fin n) ℝ),
    A.transpose = A → B.transpose = B → B * C = 1 → C * B = 1 →
    (C * A).transpose * B = B * (C * A) := by sorry

end OMA.S_mo_371583