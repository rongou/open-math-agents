import Mathlib.CategoryTheory.Monoidal.Mon

/-! # Monoid objects in a monoidal category as lax monoidal functors from 1
Source: https://mathoverflow.net/questions/218146
Credit: @yhay81

From the observation in MO 218146 ("monoids in a monoidal category are
identified with lax functors with domain 1"): for any monoidal category `C`,
the category `LaxMonoidalFunctor (Discrete PUnit) C` of lax monoidal functors
from the terminal monoidal category `Discrete PUnit` to `C` is equivalent to
the category `Mon C` of monoid objects in `C`.
-/
namespace OMA.S_mo_218146

open CategoryTheory

theorem main :
    ∀ (C : Type) [Category C] [MonoidalCategory C],
      Nonempty (LaxMonoidalFunctor (Discrete PUnit.{1}) C ≌ Mon C) := by
  sorry

end OMA.S_mo_218146
