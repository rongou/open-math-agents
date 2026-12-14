import Mathlib

/-!
# Initial cones and terminal cocones

Source: https://mathoverflow.net/questions/444152
Credit: @marcusbuffett

For any diagram in a category with an initial object, the unique cone
with that apex is initial among cones, and every initial cone has an
initial apex. Dually, a terminal object gives a terminal cocone, and
every terminal cocone then has a terminal apex.
-/

namespace OMA.S_mo_444152

open CategoryTheory Limits

universe u v u' v'

theorem main :
    ∀ (J : Type u) [Category.{v} J] (C : Type u') [Category.{v'} C] (F : J ⥤ C),
      (∀ Z : C, IsInitial Z →
        (∃ c : Cone F, c.pt = Z ∧ Nonempty (IsInitial c)) ∧
          ∀ c : Cone F, Nonempty (IsInitial c) ↔ Nonempty (IsInitial c.pt)) ∧
      (∀ Z : C, IsTerminal Z →
        (∃ c : Cocone F, c.pt = Z ∧ Nonempty (IsTerminal c)) ∧
          ∀ c : Cocone F, Nonempty (IsTerminal c) ↔ Nonempty (IsTerminal c.pt)) := by
  sorry

end OMA.S_mo_444152
