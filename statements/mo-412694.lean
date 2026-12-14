import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Lambek's lemma: the structure map of an initial `F`-algebra is an isomorphism

Source: https://mathoverflow.net/questions/412694 (question body and comments).
The question defines algebraically complete categories as those in which every endofunctor
`F` has an initial algebra, and a comment notes that an initial `F`-algebra is a fixed point
of `F` (so toposes cannot be algebraically complete because the double-power-object functor
has no fixed points). We formalize Lambek's lemma: for any category `C`, endofunctor
`F : C ⥤ C`, and initial `F`-algebra `A : CategoryTheory.Endofunctor.Algebra F`
(`CategoryTheory.Limits.IsInitial A`), the structure morphism `A.str : F.obj A.a ⟶ A.a` is an
isomorphism (`CategoryTheory.IsIso A.str`).
Credit: @yhay81

Not stated here: the open question of characterizing when presheaf categories valued in
`Set_{≤λ}` are algebraically complete and cocomplete.
-/

namespace OMA.S_mo_412694

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∀ (C : Type) [Category C] (F : C ⥤ C) (A : Endofunctor.Algebra F),
      IsInitial A → IsIso A.str := by
  sorry

end OMA.S_mo_412694
