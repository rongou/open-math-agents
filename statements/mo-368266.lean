import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic

/-!
# Basic matrix properties of the unitary group `U(n)`

Source: https://mathoverflow.net/questions/368266 (comment on the question).
In explaining why the unitary group `{g ∈ GL_n(ℂ) : g g* = 1}` is the `ℝ`-points of an
`ℝ`-group, the comment refers to the defining matrix condition of `U(n)`. We formalize the
fundamental properties of every `g : Matrix.unitaryGroup (Fin n) ℂ`: `g.1 * g.1.conjTranspose = 1`,
`g.1.conjTranspose * g.1 = 1`, `IsUnit g.1`, and `‖g.1.det‖ = 1`.
Credit: @yhay81

Not stated here: the main questions concerning root subgroups, valuations, and apartments in
Tits's Example 1.15 of quasi-split special unitary groups over local fields.
-/

namespace OMA.S_mo_368266

theorem main :
    ∀ (n : ℕ) (g : Matrix.unitaryGroup (Fin n) ℂ),
      g.1 * g.1.conjTranspose = 1 ∧
      g.1.conjTranspose * g.1 = 1 ∧
      IsUnit g.1 ∧
      ‖g.1.det‖ = 1 := by
  sorry

end OMA.S_mo_368266
