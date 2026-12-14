import Mathlib

/-! # A166597: record merit and squared-log normalization of the gap after 31397
Source: https://oeis.org/A166597
-/
namespace OMA.S_oeis_a166597

def Gap (p q : ℕ) : Prop := p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬ r.Prime

theorem main : Gap 31397 31469 ∧ 31469 - 31397 = (72 : ℕ) ∧
    ∀ p q : ℕ, p < 100000 → Gap p q →
      ((q - p : ℕ) : ℝ) / Real.log p ≤ 72 / Real.log 31397 ∧
      ((q - p : ℕ) : ℝ) / (Real.log p)^2 ≤ 72 / (Real.log 31397)^2 := by sorry
end OMA.S_oeis_a166597
