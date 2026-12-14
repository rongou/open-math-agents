import OMAStatements.S_mo_199109
import Mathlib

/-!
The product formula and the nonvanishing criterion are `Matrix.det_vandermonde` and
`Matrix.det_vandermonde_ne_zero_iff`. Permuting the points permutes the rows of the
Vandermonde matrix, which multiplies the determinant by a sign, killed by squaring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_199109.main := by
  intro N x
  refine ⟨Matrix.det_vandermonde x, sq_nonneg _, ?_, ?_⟩
  · rw [sq_pos_iff, Matrix.det_vandermonde_ne_zero_iff]
  · intro σ
    have hp : Matrix.vandermonde (x ∘ σ) = (Matrix.vandermonde x).submatrix σ id := rfl
    rw [hp, Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
