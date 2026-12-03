import Mathlib

/-!
# Are fibrations of small categories fibrations?

Source: https://mathoverflow.net/questions/461633

The question asks whether functors of small categories that can lift every arrow out of the
image of a given source object are the fibrations of a fibration category or a model category.

Formalization notes:
* `Cat.{u, u}` is the category of small categories at an arbitrary universe level.
* `LiftsOutgoing` requires a lift with the prescribed source, and an equality between the
  image of its target and the prescribed target. `eqToHom` transports along this equality
  for the comparison of the two arrows.
* `main` states that there exists a model category structure on `Cat` whose fibrations are
  exactly these functors. This is the model-category option in the question, with no
  prescribed class of weak equivalences.
-/

namespace OMA.S_mo_461633

open CategoryTheory HomotopicalAlgebra

universe u

def LiftsOutgoing {E B : Cat.{u, u}} (p : E ⟶ B) : Prop :=
  ∀ (e : E) (b : B) (f : p.toFunctor.obj e ⟶ b),
    ∃ (e' : E) (h : p.toFunctor.obj e' = b) (g : e ⟶ e'),
      p.toFunctor.map g ≫ eqToHom h = f

theorem main : ∃ M : ModelCategory Cat.{u, u},
    ∀ {E B : Cat.{u, u}} (p : E ⟶ B),
      M.categoryWithFibrations.fibrations p ↔ LiftsOutgoing p := by
  sorry

end OMA.S_mo_461633
