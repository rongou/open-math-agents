import Mathlib

/-! # Could an open problem be solved by another open problem? An example
https://math.stackexchange.com/questions/3616238/could-be-in-mathematics-an-open-problem-solved-by-another-open-problem-if-yes-a
-/
namespace OMA.S_mse_3616238

/-- Dickson's conjecture for finite families of positive-slope linear forms on the naturals. -/
def Dickson : Prop := ∀ (k : ℕ) (a b : Fin k → ℕ), (∀ i, 0 < a i) →
  (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ a i * n + b i) →
  ∀ N : ℕ, ∃ n > N, ∀ i, (a i * n + b i).Prime

theorem main : Dickson → ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by sorry

end OMA.S_mse_3616238
