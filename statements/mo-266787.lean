import Mathlib.SetTheory.Cardinal.Regular

/-!
# A new maximality principle and its consequences

Source: https://mathoverflow.net/questions/266787 (question body, items 1 and 2).
Credit: @yhay81

In the question, the author introduces a maximality principle `(MP_*)` whose cardinal-arithmetic
part states that for every uncountable regular cardinal `κ`, `2^{<κ} = κ^+`, and notes that
this immediately implies:
1. There are no strongly inaccessible cardinals (uncountable regular cardinals `κ` with
   `2^μ < κ` for all `μ < κ`).
2. For every infinite cardinal `μ`, `2^μ = μ^{++}`.

We state both consequences in `Cardinal.{0}`, defining
`powLt κ := ⨆ μ : {μ : Cardinal.{0} // μ < κ}, (2 : Cardinal.{0}) ^ μ.1`
for `2^{<κ}` and `Order.succ` for the cardinal successor.

Not stated here: consequences (3) and (4) concerning Souslin trees and forcing notions, and
the open questions on the consistency of `(MP_*)` and Foreman's maximality principle.
-/

namespace OMA.S_mo_266787

open Cardinal

/-- The cardinal `2^{<κ} = sup_{μ < κ} 2^μ` in `Cardinal.{0}`. -/
noncomputable def powLt (κ : Cardinal.{0}) : Cardinal.{0} :=
  ⨆ μ : {μ : Cardinal.{0} // μ < κ}, (2 : Cardinal.{0}) ^ μ.1

/-- If `2^{<κ} = κ^+` holds for every uncountable regular cardinal `κ`, then `2^μ = μ^{++}`
for every infinite cardinal `μ` and there is no strongly inaccessible cardinal `κ`. -/
theorem main :
    (∀ κ : Cardinal.{0}, ℵ₀ < κ → κ.IsRegular → powLt κ = Order.succ κ) →
    (∀ μ : Cardinal.{0}, ℵ₀ ≤ μ → (2 : Cardinal.{0}) ^ μ = Order.succ (Order.succ μ)) ∧
    ¬ ∃ κ : Cardinal.{0}, ℵ₀ < κ ∧ κ.IsRegular ∧ ∀ μ : Cardinal.{0}, μ < κ → (2 : Cardinal.{0}) ^ μ < κ := by
  sorry

end OMA.S_mo_266787
