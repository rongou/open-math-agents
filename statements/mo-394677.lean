import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Prime.Defs
import Mathlib.Data.Finsupp.Basic

/-!
# Unique factorization in a free commutative monoid

Source: https://mathoverflow.net/questions/394677 (comment by Wojowu on the question).

In the discussion of Beurling generalized numbers, the comment states that a free commutative
monoid on a set of primes has unique factorization. We model the free commutative monoid on a
type `α` as `Multiplicative (α →₀ ℕ)`, with generators `Multiplicative.ofAdd (Finsupp.single a 1)`
for `a : α`. We state that this monoid is cancellative, has only the trivial unit `1`, its
irreducible elements are precisely the generators, and every element factors uniquely as a
finite multiset product of generators.

Credit: @yhay81

Not stated here: the question's open-ended request for references and examples of matrix or
polynomial analogues of Beurling numbers, or norm collisions among distinct elements.
-/

namespace OMA.S_mo_394677

theorem main :
    ∀ (α : Type),
    IsCancelMul (Multiplicative (α →₀ ℕ)) ∧
    (∀ u : (Multiplicative (α →₀ ℕ))ˣ, u = 1) ∧
    (∀ x : Multiplicative (α →₀ ℕ),
      Irreducible x ↔ ∃ a : α, x = Multiplicative.ofAdd (Finsupp.single a 1)) ∧
    (∀ x : Multiplicative (α →₀ ℕ),
      ∃! s : Multiset α,
        x = (s.map fun a => Multiplicative.ofAdd (Finsupp.single a 1)).prod) := by
  sorry

end OMA.S_mo_394677
