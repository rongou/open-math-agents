import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic

/-!
# Cauchy–Binet formula and closure of totally nonnegative matrices under multiplication

Source: https://mathoverflow.net/questions/423396 (question body).
Credit: @yhay81

The question defines a matrix `g ∈ Mat_{k,n}(ℝ)` to be totally nonnegative (TNN) if all of
its minors `Δ^J_I(g)` are nonnegative. A fundamental theorem of total positivity is the
Cauchy–Binet formula for minors of a matrix product `A * B`, from which it follows
immediately that the product of two totally nonnegative matrices is totally nonnegative.

We formalize `IsTotallyNonneg A` (all `ℓ × ℓ` minors `(A.submatrix I J).det` for strictly
increasing `I : Fin ℓ ↪o Fin k`, `J : Fin ℓ ↪o Fin n` are `≥ 0`) and prove:
1. The Cauchy–Binet formula: for any `A : Matrix (Fin k) (Fin n) ℝ`,
   `B : Matrix (Fin n) (Fin m) ℝ`, and `I : Fin ℓ ↪o Fin k`, `J : Fin ℓ ↪o Fin m`,
   `((A * B).submatrix I J).det = ∑ K : Fin ℓ ↪o Fin n, (A.submatrix I K).det * (B.submatrix K J).det`;
2. Closure under matrix multiplication: if `IsTotallyNonneg A` and `IsTotallyNonneg B`,
   then `IsTotallyNonneg (A * B)`.

Not stated here: Grassmann totally nonnegative matrices, anti-diagonal matrices `Λ`, or
relations with RSK.
-/

namespace OMA.S_mo_423396

/-- A real `k × n` matrix is totally nonnegative if every `ℓ × ℓ` minor (for strictly
increasing row and column index maps `I : Fin ℓ ↪o Fin k`, `J : Fin ℓ ↪o Fin n`) is
nonnegative. -/
def IsTotallyNonneg {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) : Prop :=
  ∀ (ℓ : ℕ) (I : Fin ℓ ↪o Fin k) (J : Fin ℓ ↪o Fin n), 0 ≤ (A.submatrix I J).det

/-- Cauchy–Binet formula for all minors of a matrix product `A * B`, and closure of totally
nonnegative matrices under matrix multiplication. -/
theorem main :
    (∀ {k n m ℓ : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (I : Fin ℓ ↪o Fin k) (J : Fin ℓ ↪o Fin m),
      ((A * B).submatrix I J).det =
        ∑ K : Fin ℓ ↪o Fin n, (A.submatrix I K).det * (B.submatrix K J).det) ∧
    (∀ {k n m : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
      IsTotallyNonneg A → IsTotallyNonneg B → IsTotallyNonneg (A * B)) := by
  sorry

end OMA.S_mo_423396
