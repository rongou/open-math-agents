import Mathlib

/-!
# How much a general a theory of matrices equivalence under group actions we have?

Source: https://mathoverflow.net/questions/474198
Credit: @bry789123-star

Among the known special cases that motivate its question, the post lists the action of
`G = GL_m(F) × GL_n(F)` on the `m × n` matrices over a field `F` by
`(P, Q) ⋆ A := P⁻¹ A Q`, and states that the orbits consist of the matrices of the
same rank (matrix equivalence). This is what is stated here: `B` lies in the orbit of
`A` if and only if `A` and `B` have the same rank.
The post's actual question (is there a general theory of such orbit problems) is soft
and is not what is stated.
-/

namespace OMA.S_mo_474198

theorem main : ∀ (F : Type) [Field F] (m n : ℕ) (A B : Matrix (Fin m) (Fin n) F),
    (∃ (P : Matrix.GeneralLinearGroup (Fin m) F) (Q : Matrix.GeneralLinearGroup (Fin n) F),
      B = (↑P⁻¹ : Matrix (Fin m) (Fin m) F) * A * (↑Q : Matrix (Fin n) (Fin n) F)) ↔
    A.rank = B.rank := by
  sorry

end OMA.S_mo_474198
