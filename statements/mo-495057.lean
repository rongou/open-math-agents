import Mathlib.Logic.Function.Defs

/-!
# Injectivity of ∈-embeddings from extensionality

Source: https://mathoverflow.net/questions/495057 (comment on the question by Joel David Hamkins).
Conventions: A set-theoretic structure `(M, mem)` is modeled as a type `M : Type` with a binary
relation `mem : M → M → Prop` satisfying extensionality `∀ x y, (∀ z, mem z x ↔ mem z y) → x = y`.
This formalizes the comment's observation that any `∈`-embedding `j : M → M` (satisfying
`∀ x y, mem x y ↔ mem (j x) (j y)`) is automatically injective.
Credit: @yhay81

Not stated here: the consistency of Stratified ZF with a one-step downshifting embedding
`j(α) + 1 = α` on a preordinal `α`.
-/

namespace OMA.S_mo_495057

/-- In any extensional structure `(M, mem)`, every `mem`-preserving and `mem`-reflecting map
`j : M → M` is injective. -/
theorem main :
    ∀ (M : Type) (mem : M → M → Prop) (j : M → M),
      (∀ x y : M, (∀ z : M, mem z x ↔ mem z y) → x = y) →
      (∀ x y : M, mem x y ↔ mem (j x) (j y)) →
      Function.Injective j := by
  sorry

end OMA.S_mo_495057
