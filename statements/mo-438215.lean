import Mathlib

/-!
# A symmetric monoidal closed category with natural projections and terminal unit that is not cartesian
Source: https://mathoverflow.net/questions/438215
The asker has a symmetric monoidal closed category in which the unit is terminal (so every
`X ⊗ Y` has projections to `X` and to `Y`, and `- ⊗ X` acts as a comonad, `[X, -]` as a monad,
`- ⊗ 1 ≅ id ≅ [1, -]`) and asks whether this already forces `⊗` to be the categorical product;
he suspects not.  The claim below: it does not.  There is a symmetric monoidal closed
category (Mathlib `SemiCartesianMonoidalCategory`, i.e. the unit is terminal and the
projections are the canonical ones) in which, for some `A B`, the tensor `A ⊗ B` with its
two canonical projections is not a binary product of `A` and `B`.
(The example is the thin category on the natural numbers with the reversed order and
tensor `+`; this proof is an original construction, no published result is claimed.)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace OMA.S_mo_438215

theorem main : ∃ (C : Type) (_ : Category.{0} C) (_ : SemiCartesianMonoidalCategory C)
    (_ : BraidedCategory C) (_ : SymmetricCategory C) (_ : MonoidalClosed C),
    ∃ A B : C, ¬ Nonempty (IsLimit (BinaryFan.mk (SemiCartesianMonoidalCategory.fst A B)
      (SemiCartesianMonoidalCategory.snd A B))) := by
  sorry

end OMA.S_mo_438215
