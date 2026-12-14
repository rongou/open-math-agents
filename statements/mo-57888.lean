import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Unitary invariance of the Gram matrix of a family of complex vectors

Source: https://mathoverflow.net/questions/57888, question body
("Then one can produce the Gram matrix out of vectors `ψ_i = (α_i, β_i)†`, which is clearly
invariant under rotations.").

We formalize this in arbitrary dimension `n`: for any `n k : ℕ`, any unitary matrix
`U : Matrix.unitaryGroup (Fin n) ℂ`, and any family of vectors `v : Fin k → Fin n → ℂ`,
the Hermitian Gram matrix `G(i, j) = ∑ m : Fin n, star (v i m) * v j m` is invariant under
`v i ↦ U.1.mulVec (v i)`.

Credit: @yhay81

Not stated here: the classification of orbits of homogeneous complex polynomials under
`SU(n)` or `GL(n)` and the factorization remark for `n = 2`.
-/

namespace OMA.S_mo_57888

/-- The Hermitian Gram matrix of a family of vectors in `ℂⁿ` is invariant under the action of
the unitary group `U(n)`. -/
theorem main :
    ∀ {n k : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (v : Fin k → Fin n → ℂ) (i j : Fin k),
      ∑ m : Fin n, star (U.1.mulVec (v i) m) * U.1.mulVec (v j) m =
        ∑ m : Fin n, star (v i m) * v j m := by
  sorry

end OMA.S_mo_57888
