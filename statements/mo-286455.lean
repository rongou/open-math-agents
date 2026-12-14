import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Schur complement and block-matrix quasideterminant inverse formula

Source: https://mathoverflow.net/questions/286455 (question body quoting
Gelfand on block matrices, Frobenius/Schur complements, and quasideterminants).

We formalize the two foundational block-matrix identities for a `2 × 2` block
matrix `M = Matrix.fromBlocks A B C D`:
1. Over a commutative ring `R`, if `A` is invertible (`IsUnit A.det`), then
   `M.det = A.det * (D - C * A⁻¹ * B).det` (Schur's determinant formula).
2. Over any (possibly noncommutative) ring `R`, if `A` has a two-sided inverse
   `A'` and the Schur complement `S := D - C * A' * B` has a two-sided inverse
   `S'`, then `M` has an explicit two-sided inverse `M'` whose `(2, 2)`-block
   equals `S'` (expressing the `(2, 2)`-quasideterminant `(M⁻¹)_{22}⁻¹ = S`).

Credit: @yhay81

Not stated: Gelfand's general heredity principle for arbitrary block
subdivisions or categorical/multicategorical formulations.
-/

namespace OMA.S_mo_286455

/-- Schur's determinant formula over commutative rings and the explicit
noncommutative block-matrix inverse whose `(2, 2)`-block is the inverse of the
Schur complement `D - C * A' * B`. -/
theorem main :
    (∀ (R : Type) [CommRing R] (m n : Type) [Fintype m] [Fintype n]
      [DecidableEq m] [DecidableEq n]
      (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
      [Invertible A],
      (Matrix.fromBlocks A B C D).det = A.det * (D - C * ⅟A * B).det) ∧
    (∀ (R : Type) [Ring R] (m n : Type) [Fintype m] [Fintype n]
      [DecidableEq m] [DecidableEq n]
      (A A' : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D S' : Matrix n n R),
      A * A' = 1 → A' * A = 1 →
      (D - C * A' * B) * S' = 1 → S' * (D - C * A' * B) = 1 →
      ∃ M' : Matrix (m ⊕ n) (m ⊕ n) R,
        Matrix.fromBlocks A B C D * M' = 1 ∧
        M' * Matrix.fromBlocks A B C D = 1 ∧
        Matrix.toBlocks₂₂ M' = S') := by
  sorry

end OMA.S_mo_286455
