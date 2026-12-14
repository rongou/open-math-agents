import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.SingleObj

/-!
# Identification of one-object categories with monoids

Source: https://mathoverflow.net/questions/393347 (comment on the question:
"identification of one-object categories with monoids via the assignment
C ↦ End_C(★) = Hom_C(★, ★) when V = Sets").

Using Mathlib's `CategoryTheory.SingleObj` and `CategoryTheory.End`:
1. For every monoid `M`, the endomorphism monoid of the unique object
   `SingleObj.star M` in `SingleObj M` is isomorphic to `M`:
   `Nonempty (M ≃* CategoryTheory.End (CategoryTheory.SingleObj.star M))`.
2. Conversely, for every small category `C` with a unique object `[Unique C]`,
   `C` is equivalent as a category to `SingleObj (CategoryTheory.End (default : C))`:
   `Nonempty (CategoryTheory.SingleObj (CategoryTheory.End (default : C)) ≌ C)`.

Credit: @yhay81

Not stated: externalisation for categories internal to a non-Cartesian
monoidal category `V`, or `V`-monoids as `V`-internal categories.
-/

open CategoryTheory

namespace OMA.S_mo_393347

/-- One-object categories correspond to monoids via `M ↦ SingleObj M` and
`C ↦ End (default : C)`. -/
theorem main :
    (∀ (M : Type) [Monoid M],
      Nonempty (M ≃* End (SingleObj.star M))) ∧
    (∀ (C : Type) [SmallCategory C] [Unique C],
      Nonempty (SingleObj (End (default : C)) ≌ C)) := by
  sorry

end OMA.S_mo_393347
