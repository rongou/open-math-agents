import Mathlib.Data.Set.Finite.Basic

/-!
# Equivalence of finiteness and Dedekind-finiteness

Source: https://mathoverflow.net/questions/285931 (question body).
In discussing Mayberry's Euclidean set theory, the question states that every set is asserted
to be Dedekind finite — "no proper subset of S is in bijection with S" — and remarks that
this implies the negation of the axiom of infinity (every set is finite). In classical logic
with Choice (Lean/Mathlib), a type `α` is `Finite` if and only if no proper subset
`s ⊂ Set.univ` admits a bijection `α ≃ s`.
Credit: @yhay81

Not stated here: the main question of characterizing which theories of arithmetic are
interpretable in Mayberry's Euclidean set theory.
-/

namespace OMA.S_mo_285931

theorem main :
    ∀ (α : Type), Finite α ↔ ∀ (s : Set α), s ⊂ Set.univ → IsEmpty (α ≃ s) := by
  sorry

end OMA.S_mo_285931
