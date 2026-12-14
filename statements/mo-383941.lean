import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# A bicategorical representation theorem

Source: https://mathoverflow.net/questions/383941 (question body, unanswered).
Credit: @yhay81

The question opens by recalling the 1-categorical representation theorem: a presheaf `F` on a
category `C` is representable if and only if its category of elements `∫_C F` has a terminal
object.

In Mathlib, for a presheaf `F : Cᵒᵖ ⥤ Type`, morphisms in `F.Elements` go in the direction of
`Cᵒᵖ`, which is opposite to the covariant convention for `∫_C F` in the source. Thus `∫_C F`
corresponds to `(F.Elements)ᵒᵖ`, and the representation theorem states that `F.IsRepresentable`
holds if and only if `(F.Elements)ᵒᵖ` has a terminal object.

Not stated here: the bicategorical notion of biterminality, the counterexample in the slice
bicategory `C_{/X}`, and the open question about a bicategorical representation theorem.
-/

namespace OMA.S_mo_383941

open CategoryTheory

/-- The 1-categorical representation theorem: a presheaf `F : Cᵒᵖ ⥤ Type` on a small category `C`
is representable if and only if the opposite of its category of elements `(F.Elements)ᵒᵖ` has a
terminal object. -/
theorem main :
    ∀ (C : Type) [SmallCategory C] (F : Cᵒᵖ ⥤ Type),
      F.IsRepresentable ↔ Limits.HasTerminal (F.Elements)ᵒᵖ := by
  sorry

end OMA.S_mo_383941
