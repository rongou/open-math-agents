import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Uniqueness of the counit of an adjunction given its unit

Source: https://mathoverflow.net/questions/479330 (question body and third comment).
Credit: @yhay81

The question and its third comment note that for an adjunction `(F, G, η, ε)`, the counit
`ε` is uniquely determined by the functors `F, G` and the unit `η`. Here we formalize
this 1-categorical uniqueness statement for any two small categories `C, D`, functors
`F : C ⥤ D` and `G : D ⥤ C`, and adjunctions `adj₁ adj₂ : F ⊣ G`: if `adj₁.unit = adj₂.unit`,
then `adj₁.counit = adj₂.counit` (and in fact `adj₁ = adj₂`).

Not stated here: the main question's inquiry into the reduction of `0`-handle data in
Lurie's inductive formulation of the Cobordism Hypothesis for `(\infty, n)`-categories.
-/

namespace OMA.S_mo_479330

open CategoryTheory

theorem main : ∀ (C : Type) [SmallCategory C] (D : Type) [SmallCategory D]
    (F : C ⥤ D) (G : D ⥤ C) (adj₁ adj₂ : F ⊣ G),
    adj₁.unit = adj₂.unit → adj₁.counit = adj₂.counit ∧ adj₁ = adj₂ := by
  sorry

end OMA.S_mo_479330
