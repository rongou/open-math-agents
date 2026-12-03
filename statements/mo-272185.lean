import Mathlib

/-!
Source: https://mathoverflow.net/questions/272185
Formalization: AI-generated with Codex, submitted by @Genbox.

Unitary conjugation preserves the squared Frobenius norm, written as trace(YᴴY). This applies in particular to the tensor-product unitaries in the question; no optimal trace bound or maximization is claimed.
-/
namespace OMA.S_mo_272185

open Matrix

theorem main : ∀ (n : ℕ) (U Y : Matrix (Fin n) (Fin n) ℂ), U * Uᴴ = 1 →
    Matrix.trace ((Uᴴ * Y * U)ᴴ * (Uᴴ * Y * U)) = Matrix.trace (Yᴴ * Y) := by sorry

end OMA.S_mo_272185