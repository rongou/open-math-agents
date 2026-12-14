import Mathlib.Data.Set.Defs

/-!
# Equivalence of accessibility and absence of descending membership sets

Source: https://mathoverflow.net/questions/481299 (question body defining well-foundedness
of an element `s` as `¬ ∃ X, s ∈ X ∧ ∀ y ∈ X, ∃ z ∈ X, z ∈ y`).
Credit: @yhay81

The question defines an element `s` to be well-founded if it does not belong to any set `X`
having no minimal element under the membership relation. For any type `α`, binary relation
`r : α → α → Prop`, and element `s : α`, we prove that Lean's inductive accessibility
predicate `Acc r s` is equivalent to `¬ ∃ X : Set α, s ∈ X ∧ ∀ y ∈ X, ∃ z ∈ X, r z y`.

Not stated here: the consistency of the `NF`-style set theory whose well-founded realm obeys
`ZFC`.
-/

namespace OMA.S_mo_481299

theorem main :
    ∀ (α : Type) (r : α → α → Prop) (s : α),
      Acc r s ↔ ¬ ∃ X : Set α, s ∈ X ∧ ∀ y ∈ X, ∃ z ∈ X, r z y := by
  sorry

end OMA.S_mo_481299
