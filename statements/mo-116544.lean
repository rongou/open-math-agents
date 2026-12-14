import Mathlib.Data.Nat.Basic

/-!
# What is the simplest known arithmetic definition of exponentiation?

Source: https://mathoverflow.net/questions/116544 (question body and third comment: replacing
monotonicity by the homomorphism property `φ(x₁, y₁) ∧ φ(x₂, y₂) → φ(x₁ + x₂, y₁ * y₂)`
characterizes `2^x = y` and yields monotonicity as a corollary).
Credit: @yhay81

For any relation `φ : ℕ → ℕ → Prop` satisfying `φ 0 1`, `φ 1 2`, functionality
(`∀ x y₁ y₂, φ x y₁ → φ x y₂ → y₁ = y₂`), and the homomorphism law
(`∀ x₁ x₂ y₁ y₂, φ x₁ y₁ → φ x₂ y₂ → φ (x₁ + x₂) (y₁ * y₂)`), we state:
1. `∀ x y : ℕ, φ x y ↔ y = 2 ^ x`.
2. Monotonicity: `∀ x₁ x₂ y₁ y₂ : ℕ, x₁ ≤ x₂ → φ x₁ y₁ → φ x₂ y₂ → y₁ ≤ y₂`.

Not stated here: bounded-arithmetic provability in `IE_n` or the minimal quantifier alternation
depth `n` for defining exponentiation.
-/

namespace OMA.S_mo_116544

theorem main :
    ∀ (φ : ℕ → ℕ → Prop),
      φ 0 1 →
      φ 1 2 →
      (∀ x y₁ y₂ : ℕ, φ x y₁ → φ x y₂ → y₁ = y₂) →
      (∀ x₁ x₂ y₁ y₂ : ℕ, φ x₁ y₁ → φ x₂ y₂ → φ (x₁ + x₂) (y₁ * y₂)) →
      (∀ x y : ℕ, φ x y ↔ y = 2 ^ x) ∧
      (∀ x₁ x₂ y₁ y₂ : ℕ, x₁ ≤ x₂ → φ x₁ y₁ → φ x₂ y₂ → y₁ ≤ y₂) := by
  sorry

end OMA.S_mo_116544
