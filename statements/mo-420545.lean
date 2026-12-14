import Mathlib.Order.Heyting.Basic

/-!
# Generalized models of set theory

Source: https://mathoverflow.net/questions/420545 (comment by Andrej Bauer on unanswered question).
Credit: @yhay81

In the comments discussing Heyting-valued models of ZFC, Andrej Bauer notes that a Heyting
algebra validating the law of excluded middle is in fact Boolean.

We state this directly for any Heyting algebra `H`: if `∀ a : H, a ⊔ aᶜ = ⊤`, then for all
`a b : H`, (1) `a ⊓ aᶜ = ⊥`, (2) `aᶜᶜ = a`, and (3) `a ⇨ b = aᶜ ⊔ b`.

Not stated here: Heyting-valued or Boolean-valued models of ZFC, Diaconescu's theorem (AC
implies excluded middle), or continuous logic models of ZFC.
-/

namespace OMA.S_mo_420545

/-- A Heyting algebra validating the law of excluded middle (`∀ a, a ⊔ aᶜ = ⊤`) satisfies the
Boolean identities `a ⊓ aᶜ = ⊥`, `aᶜᶜ = a`, and `a ⇨ b = aᶜ ⊔ b`. -/
theorem main :
    ∀ (H : Type) [HeytingAlgebra H],
      (∀ a : H, a ⊔ aᶜ = ⊤) →
      ∀ a b : H, a ⊓ aᶜ = ⊥ ∧ aᶜᶜ = a ∧ a ⇨ b = aᶜ ⊔ b := by
  sorry

end OMA.S_mo_420545
