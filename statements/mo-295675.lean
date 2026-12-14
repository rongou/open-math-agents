import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic

/-!
# Tensor product of traces of von Neumann algebras

Source: https://mathoverflow.net/questions/295675
Credit: @yhay81

The question asks how to construct the tensor product of traces `τ₁ ⊗ τ₂` on a tensor product of
von Neumann algebras `(M₁, τ₁)` and `(M₂, τ₂)` and verify that it is again a faithful positive
trace. In the finite-dimensional matrix algebra setting `M_m(ℂ) ⊗ M_n(ℂ) ≅ M_{m × n}(ℂ)` realized
via the Kronecker product `Matrix.kronecker`, we formalize that the tensor product trace:
(1) factorizes on pure tensors (`trace (A ⊗ B) = trace A * trace B`),
(2) respects the `∗`-involution (`(A ⊗ B)ᴴ = Aᴴ ⊗ Bᴴ`),
(3) is tracial (`trace (X * Y) = trace (Y * X)`), and
(4) is positive and faithful (`0 ≤ (trace (Xᴴ * X)).re`, `(trace (Xᴴ * X)).im = 0`, and
`trace (Xᴴ * X) = 0 ↔ X = 0`).
-/

namespace OMA.S_mo_295675

open Matrix

theorem main :
    ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
      (A : Matrix m m ℂ) (B : Matrix n n ℂ)
      (X Y : Matrix (m × n) (m × n) ℂ),
      Matrix.trace (Matrix.kronecker A B) = Matrix.trace A * Matrix.trace B ∧
      (Matrix.kronecker A B)ᴴ = Matrix.kronecker Aᴴ Bᴴ ∧
      Matrix.trace (X * Y) = Matrix.trace (Y * X) ∧
      0 ≤ (Matrix.trace (Xᴴ * X)).re ∧
      (Matrix.trace (Xᴴ * X)).im = 0 ∧
      (Matrix.trace (Xᴴ * X) = 0 ↔ X = 0) := by
  sorry

end OMA.S_mo_295675
