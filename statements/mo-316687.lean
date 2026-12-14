import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.Basic

/-!
# Canonical Inclusion of the Unitary Group U(n) into SO(2n)

Source: https://mathoverflow.net/questions/316687 (question body).
In the proof sketch of the proposition on `Spin^c`-structures, the question begins with the
canonical inclusion `i : U(n) → SO(2n)` sending a unitary `n × n` complex matrix `U` to its
`2n × 2n` realification block matrix `[[Re U, -Im U], [Im U, Re U]]`.

Conventions: `U(n)` is `Matrix.unitaryGroup (Fin n) ℂ`. For `U : Matrix (Fin n) (Fin n) ℂ`,
its realification is
`realify U := Matrix.fromBlocks (U.map Complex.re) (-U.map Complex.im) (U.map Complex.im) (U.map Complex.re)`
in `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ`. We prove that `realify` is an injective
multiplicative homomorphism (`realify 1 = 1`, `realify (U * V) = realify U * realify V`)
mapping `Matrix.unitaryGroup (Fin n) ℂ` into `SO(2n)` (i.e., `realify U ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ`
and `(realify U).det = 1`).

Credit: @yhay81

Not stated here: lifting `U(n) → SO(2n)` to `Spin^c(2n)` and connectivity of the fiber of `Bj`.
-/

namespace OMA.S_mo_316687

/-- The realification map sending an `n × n` complex matrix `U` to the `2n × 2n` real block
matrix `[[Re U, -Im U], [Im U, Re U]]`. -/
def realify {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (U.map Complex.re) (-U.map Complex.im) (U.map Complex.im) (U.map Complex.re)

/-- The realification map is an injective multiplicative homomorphism carrying `U(n)` into
`SO(2n)` (orthogonal matrices of determinant `1`). -/
theorem main :
    ∀ n : ℕ,
      Function.Injective (@realify n) ∧
      realify (1 : Matrix (Fin n) (Fin n) ℂ) = 1 ∧
      (∀ U V : Matrix (Fin n) (Fin n) ℂ, realify (U * V) = realify U * realify V) ∧
      (∀ U : Matrix (Fin n) (Fin n) ℂ, U ∈ Matrix.unitaryGroup (Fin n) ℂ →
        realify U ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ∧ (realify U).det = 1) := by
  sorry

end OMA.S_mo_316687
