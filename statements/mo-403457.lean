import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Real.Basic

/-!
# SO(2) is abelian whereas SO(3) is non-abelian

Source: https://mathoverflow.net/questions/403457 (comments on the question)

Comments on the question contrast the maximal compact subgroup `SO(2)` of `SL(2, ℝ)`,
which is abelian, with the maximal compact subgroup `SO(3)` of `SL(3, ℝ)`, which is
non-abelian.

We formalize both statements:
1. Every two elements of `Matrix.specialOrthogonalGroup (Fin 2) ℝ` commute.
2. There exist two elements of `Matrix.specialOrthogonalGroup (Fin 3) ℝ` that do not
   commute.

Conventions: `SO(n)` is `Matrix.specialOrthogonalGroup (Fin n) ℝ` from Mathlib.

Credit: @yhay81

Not stated: Maass forms of higher weight for `GL(2)` and `GL(3)`, Casimir operators,
`K`-types, and the center of the universal enveloping algebra.
-/

namespace OMA.S_mo_403457

theorem main :
    (∀ A B : Matrix.specialOrthogonalGroup (Fin 2) ℝ, A * B = B * A) ∧
    (∃ A B : Matrix.specialOrthogonalGroup (Fin 3) ℝ, A * B ≠ B * A) := by
  sorry

end OMA.S_mo_403457
