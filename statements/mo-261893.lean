import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Truncated matrix exponential on strictly upper-triangular matrices

Source: https://mathoverflow.net/questions/261893 (question body).

In discussing a finite-dimensional nilpotent Lie algebra realized by simultaneously triangularized
nilpotent matrices and its unipotent group `N = exp(n)`, the question relies on the basic algebraic
properties of the matrix exponential on strictly upper-triangular matrices. Here we formalize
these properties over any field `K` of characteristic `0` (`CharZero K`) and any `n : ℕ`:
for any strictly upper-triangular matrix `A : Matrix (Fin n) (Fin n) K` (`∀ i j, j ≤ i → A i j = 0`),
1. `A ^ n = 0` (nilpotence);
2. the truncated exponential `expN n A = ∑ k ∈ Finset.range n, ((k.factorial : K)⁻¹) • A ^ k`
   is upper-unitriangular (entries below the diagonal vanish, diagonal entries equal `1`) and
   satisfies `(expN n A).det = 1`;
3. if `B` is also strictly upper-triangular and commutes with `A` (`A * B = B * A`), then
   `expN n (A + B) = expN n A * expN n B`.

Credit: @yhay81

Not stated here: positive-characteristic local fields with nilpotence length `l < p`, the
Campbell-Hausdorff formula for non-commuting nilpotent matrices, the adjoint/coadjoint actions,
and the open question on Hausdorff closedness of coadjoint orbits.
-/

namespace OMA.S_mo_261893

open Matrix

/-- The truncated matrix exponential `∑_{k < n} (k!)⁻¹ A^k` of an `n × n` matrix. -/
noncomputable def expN {K : Type*} [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  ∑ k ∈ Finset.range n, ((k.factorial : K)⁻¹) • A ^ k

/-- Every strictly upper-triangular `n × n` matrix over a characteristic-0 field satisfies `A ^ n = 0`,
its truncated exponential `expN n A` is upper-unitriangular with determinant `1`, and `expN n`
satisfies `expN n (A + B) = expN n A * expN n B` for commuting strictly upper-triangular matrices. -/
theorem main :
    ∀ {K : Type*} [Field K] [CharZero K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K),
      (∀ i j : Fin n, j ≤ i → A i j = 0) →
      A ^ n = 0 ∧
      (∀ i j : Fin n, j < i → expN n A i j = 0) ∧
      (∀ i : Fin n, expN n A i i = 1) ∧
      (expN n A).det = 1 ∧
      ((∀ i j : Fin n, j ≤ i → B i j = 0) → A * B = B * A →
        expN n (A + B) = expN n A * expN n B) := by
  sorry

end OMA.S_mo_261893
