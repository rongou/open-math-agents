import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Initial object of the idempotent completion (Karoubi envelope)

Source: https://mathoverflow.net/questions/432542 (third comment on the question).

The question asks why the idempotent completion of a small `∞`-category with `κ`-small colimits
has `κ`-small colimits. The third comment reduces `κ = ω` to pushouts and an initial object,
observing that the initial object of the idempotent completion is just the initial object of `C`.

We formalize this for 1-categories using Mathlib's Karoubi envelope `Idempotents.Karoubi C` and
canonical embedding `Idempotents.toKaroubi C : C ⥤ Idempotents.Karoubi C`: if `I : C` is an
initial object of `C` (`Limits.IsInitial I`), then `(Idempotents.toKaroubi C).obj I` is an
initial object of `Idempotents.Karoubi C`.

Conventions: `C` is a small category (`Type`, `CategoryTheory.SmallCategory C`), and initiality
is `Nonempty (Limits.IsInitial ...)`.

Credit: @yhay81

Not stated here: `∞`-categories, pushouts in the idempotent completion, `Ind_κ(C)`, and
Theorem 5.5.1.1 of Lurie's *Higher Topos Theory*.
-/

namespace OMA.S_mo_432542

open CategoryTheory

theorem main :
    ∀ (C : Type) [SmallCategory C] (I : C),
      Nonempty (Limits.IsInitial I) →
      Nonempty (Limits.IsInitial ((Idempotents.toKaroubi C).obj I)) := by
  sorry

end OMA.S_mo_432542
