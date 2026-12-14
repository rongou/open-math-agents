import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Pointwise Gauss-Codazzi / Chern-Weil trace identity for Simpson's Lemma 3.2

Source: https://mathoverflow.net/questions/486796
Credit: @yhay81

The question asks how to derive Simpson's Chern-Weil degree formula (Lemma 3.2) for a
holomorphic subbundle `F ⊂ E` with Hermitian orthogonal projection `π` (`π² = π`, `π* = π`):
`deg(F) = (i / (2π n)) ∫ tr(π Λ F_∇) ω^n - (1 / (2π n)) ∫ |∂̄π|_h² ω^n`.

At the pointwise algebraic level (Gauss-Codazzi equation), holomorphicity of `F` gives
`(1 - π) (∂̄π) = 0` and `(∂̄π) π = 0`, so `A = ∂̄π` satisfies `π A = A` and `A = π A (1 - π)`.
The induced subbundle curvature `i Λ F_F = π (i Λ F_E) π - A A*` then obeys the exact
Chern-Weil trace identity
`tr(π H π - A A*) = tr(π H) - ‖A‖_F²`
(where `H = i Λ F_E` and `‖A‖_F² = ∑_{i,j} ‖A_{i,j}‖²`), and taking real parts yields
`Re tr(π H π - A A*) = Re tr(π H) - ∑_{i,j} ‖A_{i,j}‖² ≤ Re tr(π H)`.
-/

namespace OMA.S_mo_486796

open Matrix

/-- Pointwise Gauss-Codazzi / Chern-Weil trace identity for a Hermitian orthogonal
projection `P` (`P * P = P`, `Pᴴ = P`) and off-diagonal second fundamental form `A`
satisfying `(1 - P) * A = 0` and `A * P = 0` (modeling `∂̄π` for a holomorphic subbundle). -/
theorem main :
    ∀ (n : ℕ) (P A H : Matrix (Fin n) (Fin n) ℂ),
      P * P = P →
      Pᴴ = P →
      (1 - P) * A = 0 →
      A * P = 0 →
      P * A = A ∧
      P * (A * Aᴴ) * P = A * Aᴴ ∧
      Matrix.trace (P * H * P - A * Aᴴ) =
        Matrix.trace (P * H) - ∑ i : Fin n, ∑ j : Fin n, ((‖A i j‖ ^ 2 : ℝ) : ℂ) ∧
      (Matrix.trace (P * H * P - A * Aᴴ)).re =
        (Matrix.trace (P * H)).re - ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 ∧
      (Matrix.trace (P * H * P - A * Aᴴ)).re ≤ (Matrix.trace (P * H)).re := by
  sorry

end OMA.S_mo_486796
