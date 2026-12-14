import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Monoid objects in `Type` and `ModuleCat R`

Source: https://mathoverflow.net/questions/402815, question body
("A monoid is a monoid in `(Sets, ×, pt)`; ... An `R`-algebra is a monoid in
`(Mod_R, ⊗_R, R)`").

We formalize both categorical equivalences in universe `0`:
1. `Nonempty (Mon (Type 0) ≌ MonCat.{0})`.
2. For every commutative ring `R : Type`, `Nonempty (Mon (ModuleCat.{0} R) ≌ AlgCat.{0} R)`.

Credit: @yhay81

Not stated here: semirings, graded/differential algebras, and the question's main query
about PD-, `λ`-, `ψ`-, and `δ`-rings as monoids in monoidal categories.
-/

namespace OMA.S_mo_402815

open CategoryTheory

/-- Monoid objects in `Type 0` are equivalent to `MonCat.{0}`, and for any commutative ring
`R`, monoid objects in `ModuleCat.{0} R` are equivalent to `AlgCat.{0} R`. -/
theorem main :
    Nonempty (Mon (Type 0) ≌ MonCat.{0}) ∧
    ∀ (R : Type) [CommRing R], Nonempty (Mon (ModuleCat.{0} R) ≌ AlgCat.{0} R) := by
  sorry

end OMA.S_mo_402815
