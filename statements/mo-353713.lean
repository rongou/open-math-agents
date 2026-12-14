import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Transitivity of `GL_n(F)` on nonzero vectors of `F^n`

Source: https://mathoverflow.net/questions/353713 (question body).
The question studies the natural action of `GL(n, q)` on `X = F_q^n` (and `X × X`). We
formalize the basic structural fact for this action over any field `F`: `GL_n(F)` acts
transitively on nonzero vectors of `F^n` — for any nonzero `u, v : Fin n → F`, there exists
`M : Matrix.GeneralLinearGroup (Fin n) F` such that `M.val.mulVec u = v`.
Credit: @yhay81

Not stated here: the classification of subrepresentations of the permutation representation
`F_q^{X × X}` under the diagonal action of `GL(n, q)`.
-/

namespace OMA.S_mo_353713

theorem main :
    ∀ (F : Type) [Field F] (n : ℕ) (u v : Fin n → F),
      u ≠ 0 → v ≠ 0 →
      ∃ (M : Matrix.GeneralLinearGroup (Fin n) F), M.val.mulVec u = v := by
  sorry

end OMA.S_mo_353713
