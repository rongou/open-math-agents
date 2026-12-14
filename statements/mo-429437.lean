import Mathlib.CategoryTheory.SingleObj

/-!
# Is every compact sifted $\infty$-category trivial?

Source: https://mathoverflow.net/questions/429437 (question body, unanswered).
Credit: @yhay81

The question introduces `Idem`, the walking idempotent, noting that a functor `Idem → D`
corresponds to an object in `D` equipped with an idempotent endomorphism.

We define the 2-element idempotent monoid `IdemMon = {one, idem}` with `idem * idem = idem`,
let `Idem := CategoryTheory.SingleObj IdemMon`, and state the 1-categorical universal property:
for any small category `D`, functors `Idem ⥤ D` are in bijection with pairs `(X, e)` consisting
of an object `X : D` and an idempotent morphism `e : X ⟶ X` (`e ≫ e = e`).

Not stated here: `∞`-categories, coherent idempotents, sifted `∞`-categories, or the open
question on whether every compact sifted `∞`-category admits a final functor from `Idem`.
-/

namespace OMA.S_mo_429437

open CategoryTheory

/-- The two-element monoid `{1, e}` with `e * e = e`. -/
inductive IdemMon : Type
  | one
  | idem

instance : Monoid IdemMon where
  one := .one
  mul
    | .one, x => x
    | .idem, _ => .idem
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- The walking idempotent category `Idem = SingleObj IdemMon`. -/
abbrev Idem : Type := SingleObj IdemMon

/-- For any small category `D`, functors `Idem ⥤ D` are in bijection with objects `X : D`
equipped with an idempotent endomorphism `e : X ⟶ X` (`e ≫ e = e`). -/
theorem main :
    ∀ (D : Type) [SmallCategory D],
      Nonempty ((Idem ⥤ D) ≃ Σ X : D, {e : X ⟶ X // e ≫ e = e}) := by
  sorry

end OMA.S_mo_429437
