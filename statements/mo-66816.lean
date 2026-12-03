import Mathlib

/-! # Primes of the form x² + ny² with prime swaps
https://mathoverflow.net/questions/66816 -/
namespace OMA.S_mo_66816

/-- Positive primitive irreducible binomial cases of Schinzel's hypothesis H. -/
def H : Prop := ∀ k : ℕ, ∀ a b e : Fin k → ℕ, (∀ i, 0 < a i ∧ 0 < b i ∧ Nat.Coprime (a i) (b i) ∧ (e i = 1 ∨ e i = 2)) → (∀ l : ℕ, Nat.Prime l → ∃ t : ℕ, ∀ i, ¬ l ∣ a i*t^(e i)+b i) → ∀ B : ℕ, ∃ t > B, ∀ i, Nat.Prime (a i*t^(e i)+b i)

def Friends (p q n : ℕ) : Prop := 1 < n ∧ p ≠ q ∧ Nat.Prime p ∧ Nat.Prime q ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ p = x^2+n*y^2 ∧ q = y^2+n*x^2

theorem main : H → (∀ n : ℕ, 1 < n → ∀ B : ℕ, ∃ p q, B < p ∧ Friends p q n) ∧ (∀ k : ℕ, ∃ p : ℕ, Nat.Prime p ∧ ∃ q n : Fin k → ℕ, Function.Injective q ∧ Function.Injective n ∧ ∀ i, Friends p (q i) (n i)) := by sorry
end OMA.S_mo_66816
