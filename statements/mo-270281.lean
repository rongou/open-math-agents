import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic

/-!
# Positivity of maximal minors of the tree amplituhedron map A * Zᵀ

Source: https://mathoverflow.net/questions/270281 (question body: let `Z` be a
`(k+m) × n` real matrix with maximal minors positive, and `A ∈ Gr_{k,n}^{≥ 0}` have all
maximal `k × k` minors nonnegative with at least one nonzero; the tree amplituhedron map
sends `A ↦ A Z^t`).

If `A : Matrix (Fin k) (Fin n) ℝ` has all maximal `k × k` minors (over strictly increasing
column selections `Fin k ↪o Fin n`) nonnegative with at least one strictly positive, and
`Z : Matrix (Fin (k + m)) (Fin n) ℝ` has all `k × k` minors (over strictly increasing row
and column selections) strictly positive, then every maximal `k × k` minor of
`A * Z.transpose` is strictly positive.

Credit: @yhay81

Not stated here: definition of loop amplituhedrons.
-/

namespace OMA.S_mo_270281

theorem main :
    ∀ (k m n : ℕ) (A : Matrix (Fin k) (Fin n) ℝ) (Z : Matrix (Fin (k + m)) (Fin n) ℝ),
      (∀ I : Fin k ↪o Fin n, 0 ≤ (A.submatrix id I).det) →
      (∃ I₀ : Fin k ↪o Fin n, 0 < (A.submatrix id I₀).det) →
      (∀ (J : Fin k ↪o Fin (k + m)) (I : Fin k ↪o Fin n), 0 < (Z.submatrix J I).det) →
      ∀ J : Fin k ↪o Fin (k + m), 0 < ((A * Z.transpose).submatrix id J).det := by
  sorry

end OMA.S_mo_270281
