import Mathlib.Order.Heyting.Basic

/-!
# Glivenko's theorem: regular elements of a Heyting algebra form a Boolean algebra

Source: https://mathoverflow.net/questions/168841 (question body and comment 1: double negation
in Heyting-valued models of intuitionistic ZF).

Conventions: for any `HeytingAlgebra H` (`H : Type`), we state the double-negation identities
`(a ⊔ b)ᶜ = aᶜ ⊓ bᶜ`, `(a ⊓ b)ᶜᶜ = aᶜᶜ ⊓ bᶜᶜ`, and `aᶜᶜᶜ = aᶜ`, and prove that the regular
elements `aᶜᶜ = a` are closed under `⊥`, `⊤`, `⊓`, `ᶜ`, and the regularized join
`regSup a b = (a ⊔ b)ᶜᶜ`, and satisfy the Boolean algebra axioms (least upper bound property
for `regSup`, distributivity `a ⊓ regSup b c = regSup (a ⊓ b) (a ⊓ c)`, and complement laws
`regSup a aᶜ = ⊤` and `a ⊓ aᶜ = ⊥`).

Credit: @yhay81

Not stated here: co-Heyting-valued models of paraconsistent set theory and the main question
seeking references and axiomatizations for paraconsistent set theory.
-/

namespace OMA.S_mo_168841

/-- The regularized join `a ⊔_R b = (a ⊔ b)ᶜᶜ` on a Heyting algebra. -/
def regSup {H : Type} [HeytingAlgebra H] (a b : H) : H :=
  (a ⊔ b)ᶜᶜ

/-- Glivenko's theorem for Heyting algebras: double-negation identities and the Boolean algebra
structure on regular elements `{a : H // aᶜᶜ = a}` with join `regSup a b = (a ⊔ b)ᶜᶜ`. -/
theorem main :
    ∀ (H : Type) [HeytingAlgebra H],
      (∀ a b : H, (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ ∧ (a ⊓ b)ᶜᶜ = aᶜᶜ ⊓ bᶜᶜ ∧ aᶜᶜᶜ = aᶜ) ∧
      ((⊥ : H)ᶜᶜ = ⊥ ∧ (⊤ : H)ᶜᶜ = ⊤) ∧
      (∀ a b : H, aᶜᶜ = a → bᶜᶜ = b →
        (a ⊓ b)ᶜᶜ = a ⊓ b ∧ (aᶜ)ᶜᶜ = aᶜ ∧ (regSup a b)ᶜᶜ = regSup a b ∧
        a ≤ regSup a b ∧ b ≤ regSup a b ∧
        (∀ c : H, cᶜᶜ = c → a ≤ c → b ≤ c → regSup a b ≤ c) ∧
        regSup a aᶜ = ⊤ ∧ a ⊓ aᶜ = ⊥) ∧
      (∀ a b c : H, aᶜᶜ = a → bᶜᶜ = b → cᶜᶜ = c →
        a ⊓ regSup b c = regSup (a ⊓ b) (a ⊓ c)) := by
  sorry

end OMA.S_mo_168841
