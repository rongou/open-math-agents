import Mathlib.Init

/-!
# Eckmann-Hilton Obstruction to Delooping Non-Abelian Groups

Source: https://mathoverflow.net/questions/384363 (question body, paragraph 1).
In motivating the classification of deloopings of `n`-categories, the question remarks that a
group `G` can be delooped to a 2-category (with one object and one 1-morphism) only if `G` is
abelian, "as the Eckmann-Hilton argument shows."

Conventions: we state the Eckmann-Hilton theorem for any type `M` equipped with two binary
operations `m₁ m₂ : M → M → M` with two-sided identities `e₁ e₂ : M` satisfying the
interchange law `m₁ (m₂ a b) (m₂ c d) = m₂ (m₁ a c) (m₁ b d)`: then `e₁ = e₂`, `m₁ = m₂`, and
`m₁` is commutative and associative.

Credit: @yhay81

Not stated here: classification of deloopings of higher `n`-categories by cohomology.
-/

namespace OMA.S_mo_384363

/-- Eckmann-Hilton theorem: two unital binary operations satisfying the interchange law
have the same identity, coincide, and are commutative and associative. -/
theorem main :
    ∀ (M : Type*) (m₁ m₂ : M → M → M) (e₁ e₂ : M),
      (∀ x, m₁ e₁ x = x ∧ m₁ x e₁ = x) →
      (∀ x, m₂ e₂ x = x ∧ m₂ x e₂ = x) →
      (∀ a b c d, m₁ (m₂ a b) (m₂ c d) = m₂ (m₁ a c) (m₁ b d)) →
        e₁ = e₂ ∧ m₁ = m₂ ∧ (∀ a b, m₁ a b = m₁ b a) ∧ (∀ a b c, m₁ (m₁ a b) c = m₁ a (m₁ b c)) := by
  sorry

end OMA.S_mo_384363
