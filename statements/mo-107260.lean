import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The center of GL_n(F) consists of nonzero scalar matrices and is isomorphic to F^x

Source: https://mathoverflow.net/questions/107260 (first comment on the unanswered question).
Credit: @yhay81

In the first comment on the question, the commenter notes that the center of $\mathrm{GL}_k$
acts as the diagonal scalar matrices (giving a 1-dimensional kernel for the torus action). This
statement formalizes the classical matrix-group fact: for any field $F$ and any $n \ge 1$, the
center `Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F)` consists precisely of the
nonzero scalar matrices `(c : F) • 1` ($c \in F^\times$), and is isomorphic as a group to
`Fˣ`.

Not stated here: equivariant quantum cohomology or K-theory of tautological bundles over a
Grassmannian.
-/

namespace OMA.S_mo_107260

/-- For any field `F` and `n ≥ 1`, the center of `GL_n(F)` consists precisely of the nonzero
scalar matrices and is isomorphic to `Fˣ`. -/
theorem main :
    ∀ (F : Type) [Field F] (n : ℕ), 1 ≤ n →
      (∀ A : Matrix.GeneralLinearGroup (Fin n) F,
        A ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F) ↔
          ∃ c : Fˣ, A.1 = (c : F) • (1 : Matrix (Fin n) (Fin n) F)) ∧
      Nonempty (Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F) ≃* Fˣ) := by
  sorry

end OMA.S_mo_107260
