import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Ideal.Defs

/-!
# Mirabolic congruence subgroup `K(I)` in `GL_{n+1}(R)`

Source: https://mathoverflow.net/questions/280568 (question body, "Filtration for GL_n").
Credit: @yhay81

In describing the Casselman / Jacquet-Piatetski-Shapiro-Shalika congruence filtration on
`GL_n`, the question defines `K(I)` as the subset of invertible matrices whose last row
is congruent to `(0, ..., 0, 1)` modulo an ideal `I` (in the question, `I = p^m O_F`),
and states that `K(I)` is a subgroup of `GL_n`.

Here we formalize this subgroup property for any commutative ring `R`, any ideal `I` of `R`,
and any `n : ℕ` (dimension `n + 1`): the set of matrices `A ∈ Matrix.GeneralLinearGroup
(Fin (n + 1)) R` such that `A.val (Fin.last n) j - (1 : Matrix _ _ R) (Fin.last n) j ∈ I`
for all `j : Fin (n + 1)` forms a `Subgroup` of `Matrix.GeneralLinearGroup (Fin (n + 1)) R`.

Not stated here: the main question's inquiry into a conceptual explanation for the
filtrations of congruence subgroups across `GL_n`, `U(1, 1)`, and other reductive groups.
-/

namespace OMA.S_mo_280568

theorem main : ∀ (R : Type) [CommRing R] (I : Ideal R) (n : ℕ),
    ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) R),
      ∀ A : Matrix.GeneralLinearGroup (Fin (n + 1)) R,
        A ∈ H ↔ ∀ j : Fin (n + 1),
          A.val (Fin.last n) j - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j ∈ I := by
  sorry

end OMA.S_mo_280568
