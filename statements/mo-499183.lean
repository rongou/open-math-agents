import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Block-diagonal Levi embedding `GL_r(R) × GL_s(R) ↪ GL_{r+s}(R)`

Source: https://mathoverflow.net/questions/499183 (comment by LSpice on the question).

In discussing parabolic and Levi subgroups of `GL_n`, the comment notes that standard Levi
subgroups of `GL_n` are products of smaller general linear groups `GL_r × GL_s`. We state the
canonical block-diagonal embedding for any commutative ring `R` and `r, s : ℕ`: there exists an
injective group homomorphism
`φ : Matrix.GeneralLinearGroup (Fin r) R × Matrix.GeneralLinearGroup (Fin s) R →* Matrix.GeneralLinearGroup (Fin r ⊕ Fin s) R`
whose underlying matrix is `Matrix.fromBlocks A.val 0 0 B.val`, and whose determinant satisfies
`(φ (A, B)).val.det = A.val.det * B.val.det`.

Credit: @yhay81

Not stated here: degeneracy functors on parabolic subgroups of `SL_n` or extensions to
arbitrary reductive groups and root data.
-/

namespace OMA.S_mo_499183

theorem main :
    ∀ (R : Type) [CommRing R] (r s : ℕ),
      ∃ φ : Matrix.GeneralLinearGroup (Fin r) R × Matrix.GeneralLinearGroup (Fin s) R →*
          Matrix.GeneralLinearGroup (Fin r ⊕ Fin s) R,
        Function.Injective φ ∧
        (∀ A B, (φ (A, B)).val = Matrix.fromBlocks A.val 0 0 B.val) ∧
        (∀ A B, (φ (A, B)).val.det = A.val.det * B.val.det) := by
  sorry

end OMA.S_mo_499183
