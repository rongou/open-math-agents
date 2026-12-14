import Mathlib.Order.Hom.Basic

/-!
# Uniqueness of transfinite sorting for sequences of distinct elements

Source: https://mathoverflow.net/questions/500566 (question body and second comment).

The question considers well-ordered sequences of distinct characters from a well-ordered alphabet
and states that each such sequence has a unique sorted permutation. We formalize both:
1. Rigidity of well-orders: any two order isomorphisms `e₁ e₂ : α ≃o β` between well-ordered
   linear orders (`[LinearOrder α] [WellFoundedLT α]`, `[LinearOrder β] [WellFoundedLT β]`)
   are equal (`e₁ = e₂`).
2. Uniqueness of transfinite sorting: for any injective sequence `f : ι → α` into a well-ordered
   alphabet `α`, if `e₁ : ι ≃ β₁` and `e₂ : ι ≃ β₂` are bijections to well-ordered index types
   making `f ∘ e₁.symm` and `f ∘ e₂.symm` strictly increasing (`StrictMono`), then there is a
   unique order isomorphism `φ : β₁ ≃o β₂` satisfying `∀ i : ι, φ (e₁ i) = e₂ i`. In particular,
   if `β₁ = β₂` (same well-ordered index type), then `e₁ = e₂`.

Conventions: well-ordered linear orders are `[LinearOrder α] [WellFoundedLT α]`, and sorted
sequences of distinct elements are strictly monotone maps `StrictMono`.

Credit: @yhay81

Not stated here: ordinal Turing machines (OTMs), transfinite comparison complexity bounds,
and list modification operations.
-/

namespace OMA.S_mo_500566

theorem main :
    (∀ (α β : Type) [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
        (e₁ e₂ : α ≃o β), e₁ = e₂) ∧
    (∀ (ι α β₁ β₂ : Type)
        [LinearOrder α] [WellFoundedLT α]
        [LinearOrder β₁] [WellFoundedLT β₁]
        [LinearOrder β₂] [WellFoundedLT β₂]
        (f : ι → α) (e₁ : ι ≃ β₁) (e₂ : ι ≃ β₂),
        StrictMono (f ∘ e₁.symm) →
        StrictMono (f ∘ e₂.symm) →
        ∃! φ : β₁ ≃o β₂, ∀ i : ι, φ (e₁ i) = e₂ i) := by
  sorry

end OMA.S_mo_500566
