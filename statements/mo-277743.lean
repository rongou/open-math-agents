import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Basic

/-!
# Equicardinality of finite bases in a pregeometry (Steinitz exchange theorem)

Source: https://mathoverflow.net/questions/277743 (question body and comments).

The question studies pregeometries (closure operators satisfying the Steinitz exchange property,
as in geometric first-order theories) and asks for a notion of equivalence of pregeometries.
We formalize the fundamental basis-cardinality theorem for any pregeometry `(X, cl)`:
if `cl : Set X → Set X` is extensive, monotone, idempotent, and satisfies the Steinitz exchange
property (`b ∈ cl (insert a A) → b ∉ cl A → a ∈ cl (insert b A)`), then any two finite bases
`B₁, B₂ : Finset X` (both independent and spanning) have the same cardinality `B₁.card = B₂.card`.

Conventions: `B : Finset X` is independent if `∀ x ∈ B, x ∉ cl (B.erase x : Set X)` (using
`DecidableEq X` via `↑B \ {x}`), and spanning if `∀ x : X, x ∈ cl (B : Set X)`.

Credit: @yhay81

Not stated here: monster models of first-order theories, algebraic closure `acl`, biinterpretability,
and equivalence of pregeometries.
-/

namespace OMA.S_mo_277743

theorem main :
    ∀ (X : Type) (cl : Set X → Set X),
      (∀ A : Set X, A ⊆ cl A) →
      (∀ A B : Set X, A ⊆ B → cl A ⊆ cl B) →
      (∀ A : Set X, cl (cl A) ⊆ cl A) →
      (∀ (A : Set X) (a b : X), b ∈ cl (insert a A) → b ∉ cl A → a ∈ cl (insert b A)) →
      ∀ (B₁ B₂ : Finset X),
        (∀ x ∈ B₁, x ∉ cl ((B₁ : Set X) \ {x})) →
        (∀ x : X, x ∈ cl (B₁ : Set X)) →
        (∀ x ∈ B₂, x ∉ cl ((B₂ : Set X) \ {x})) →
        (∀ x : X, x ∈ cl (B₂ : Set X)) →
        B₁.card = B₂.card := by
  sorry

end OMA.S_mo_277743
