import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Retract

/-!
# Fully faithful functor whose essential image generates by retracts is an equivalence

Source: https://mathoverflow.net/questions/230380, question body ("Assume every object of
$\mathcal C$ is a summand of an object in the image of this functor $Rep_G \to \mathcal C$.
To check that this functor $Rep_G \to \mathcal C$ is an equivalence, it is sufficient to check
that it is fully faithful. (Essential surjectivity follows from fullness and the summand
condition.)").

In Mathlib, we state this for any small categories `C` and `D` with `[IsIdempotentComplete C]`
and any fully faithful functor `F : C ⥤ D` (`[F.Full] [F.Faithful]`): if every object `Y : D`
is a retract of `F.obj X` for some `X : C` (`∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X))`),
then `F` is essentially surjective (`F.EssSurj`) and an equivalence (`F.IsEquivalence`).

Credit: @yhay81

Not stated here: the main question on whether fully faithfulness of `Rep_G → C` can be checked
on finitely many objects without a fibre functor.
-/

namespace OMA.S_mo_230380

open CategoryTheory

theorem main :
    ∀ (C D : Type) [Category.{0} C] [Category.{0} D] [IsIdempotentComplete C]
      (F : C ⥤ D) [F.Full] [F.Faithful],
      (∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X))) →
        F.EssSurj ∧ F.IsEquivalence := by
  sorry

end OMA.S_mo_230380
