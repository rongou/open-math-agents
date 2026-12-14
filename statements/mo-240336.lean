import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Does S_5 embed into PGL_2(C)?

Source: https://mathoverflow.net/questions/240336 (comment 3 by the question author).
Credit: @yhay81

In comment 3, the author asserts as an example of the classification of finite subgroups
of `PGL₂(ℂ)` that `S₅` is a finite subgroup of `PGL₂(ℂ)` ("the finite subgroups of
PGL_2(C) are the dihedral groups D_2n and A_5 S_4 and S_5").

Here `PGL₂(ℂ)` is formalized as the quotient of `Matrix.GeneralLinearGroup (Fin 2) ℂ` by
its center `Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)`. The statement asserts
the existence of an injective group homomorphism from `Equiv.Perm (Fin 5)` into this
quotient (which is false, and is disproved via `OMA.disproof`).

Not stated here: the classification of finite subgroups of `PGSp₄(ℂ)`.
-/

namespace OMA.S_mo_240336

theorem main :
    ∃ φ : Equiv.Perm (Fin 5) →*
        (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
          Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)),
      Function.Injective φ := by
  sorry

end OMA.S_mo_240336
