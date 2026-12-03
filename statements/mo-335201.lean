import Mathlib

/-!
# The bracket identity and cosimplicial compatibility
MathOverflow question 335201 gives an identity involving a codegeneracy s,
two cofaces d₀,d₁, and Lie brackets, and notes that the object is not generally
a cosimplicial Lie algebra. We formalize the precise obstruction: if the same
identity holds and s also preserves brackets, then the lower bracket is zero.
Only the two cosimplicial section identities are needed; this works for arbitrary
binary operations on the upper type and an additive group on the lower type.

Source: https://mathoverflow.net/questions/335201
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_335201

theorem main : ∀ (A B : Type) [AddGroup A] (s : B → A) (d₀ d₁ : A → B)
    (ba : A → A → A) (bb : B → B → B),
    (∀ y, s (d₀ y) = y) → (∀ y, s (d₁ y) = y) →
    (∀ x y, s (bb x y) = ba (s x) (s y)) →
    (∀ x y, ba (s x) y = s (bb x (d₀ y)) + s (bb x (d₁ y))) →
    ∀ a b, ba a b = 0 := by sorry

end OMA.S_mo_335201