import Mathlib.Data.Finsupp.Order
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Local structure in the stochastic sandpile model
Source: https://mathoverflow.net/questions/136580
Credit: @yhay81

In the one-dimensional Manna stochastic sandpile model on `ℤ`, a finite chip
configuration `c : ℤ →₀ ℕ` fires at an active site `x` (`2 ≤ c x`) by moving
two chips independently by `s₁, s₂ ∈ {-1, 1}`, yielding
`c' = (c - Finsupp.single x 2) + Finsupp.single (x + s₁) 1 + Finsupp.single (x + s₂) 1`.

We prove that every firing step:
1. Preserves the total number of chips `∑ y, c y`.
2. Changes the second moment `M(c) = ∑ y, (c y : ℤ) * y ^ 2` by `2 + 2 * (s₁ + s₂) * x`.
3. In expectation over the 4 equiprobable outcomes `(s₁, s₂) ∈ {-1, 1}²`, increases
   the second moment by exactly `+2` (i.e. the sum of the 4 post-firing second
   moments equals `4 * (M(c) + 2)`).
-/
namespace OMA.S_mo_136580

noncomputable def fire (c : ℤ →₀ ℕ) (x s₁ s₂ : ℤ) : ℤ →₀ ℕ :=
  c - Finsupp.single x 2 + Finsupp.single (x + s₁) 1 + Finsupp.single (x + s₂) 1

def totalChips (c : ℤ →₀ ℕ) : ℕ :=
  c.sum (fun _ k => k)

def secondMoment (c : ℤ →₀ ℕ) : ℤ :=
  c.sum (fun y k => (k : ℤ) * y ^ 2)

theorem main :
    ∀ (c : ℤ →₀ ℕ) (x : ℤ), 2 ≤ c x →
      (∀ (s₁ s₂ : ℤ), (s₁ = -1 ∨ s₁ = 1) → (s₂ = -1 ∨ s₂ = 1) →
        totalChips (fire c x s₁ s₂) = totalChips c ∧
        secondMoment (fire c x s₁ s₂) = secondMoment c + 2 + 2 * (s₁ + s₂) * x) ∧
      secondMoment (fire c x (-1) (-1)) +
        secondMoment (fire c x (-1) 1) +
        secondMoment (fire c x 1 (-1)) +
        secondMoment (fire c x 1 1) =
        4 * (secondMoment c + 2) := by
  sorry

end OMA.S_mo_136580
