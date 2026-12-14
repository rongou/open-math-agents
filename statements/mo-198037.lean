import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Equalizer of two distinct functors from the terminal category to the 2-object indiscrete category

Source: https://mathoverflow.net/questions/198037, comments on the question ("if 1 and 2 are
indiscrete categories with 1 respectively 2 objects and one morphism between any pair of objects,
then what is the equalizer of two different functors 1→2? It can only be the empty category").

In Mathlib, small categories form `Cat.{0, 0}`, the terminal category is
`OneCat := Cat.of (Discrete PUnit)`, the empty category is `EmptyCat := Cat.of (Discrete PEmpty)`,
and the 2-object indiscrete category is `TwoCat := Cat.of IndiscreteBool` where `IndiscreteBool`
has two objects `f, t` and `Hom _ _ = PUnit`. For the two constant functors `f0, f1 : OneCat ⟶ TwoCat`
picking `f` and `t`, we state that the fork `Fork.ofι emptyToOne ...` is a limit cone (equalizer)
in `Cat.{0, 0}`.

Credit: @yhay81

Not stated here: whether the category of model categories admits a model category structure.
-/

namespace OMA.S_mo_198037

open CategoryTheory CategoryTheory.Limits

inductive IndiscreteBool : Type
  | f
  | t

instance : Category.{0} IndiscreteBool where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

def OneCat : Cat.{0, 0} := Cat.of (Discrete PUnit)
def TwoCat : Cat.{0, 0} := Cat.of IndiscreteBool
def EmptyCat : Cat.{0, 0} := Cat.of (Discrete PEmpty)

def f0 : OneCat ⟶ TwoCat :=
  (Functor.const (Discrete PUnit) |>.obj IndiscreteBool.f).toCatHom

def f1 : OneCat ⟶ TwoCat :=
  (Functor.const (Discrete PUnit) |>.obj IndiscreteBool.t).toCatHom

def emptyToOne : EmptyCat ⟶ OneCat :=
  { toFunctor :=
      { obj := fun x => PEmpty.elim x.as
        map := fun {x _} _ => PEmpty.elim x.as
        map_id := fun x => PEmpty.elim x.as
        map_comp := fun {x _ _} _ _ => PEmpty.elim x.as } }

theorem main :
    Nonempty (IsLimit (Fork.ofι emptyToOne (f := f0) (g := f1) (by
      apply Cat.ext
      apply Functor.ext
      · intro x; exact PEmpty.elim x.as
      · intro x; exact PEmpty.elim x.as))) := by
  sorry

end OMA.S_mo_198037
