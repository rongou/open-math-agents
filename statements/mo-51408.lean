import Mathlib
/-! # Computable distribution on [0,1] with C-infinity distribution function
https://mathoverflow.net/questions/51408
-/
namespace OMA.S_mo_51408

/-- Effective uniform approximation on the compact interval: with input precision
`m n`, a rational approximation to the argument suffices to compute the output
with error at most `2⁻ⁿ`. The evaluator takes a coded rational and precision. -/
def Effective (p : ℝ → ℝ) : Prop := ∃ m : ℕ → ℕ, Computable m ∧ ∃ c : Nat.Partrec.Code,
  ∀ n : ℕ, ∀ q : ℚ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - q| ≤ (1/2 : ℝ)^(m n) →
    ∃ r : ℚ, Encodable.encode r ∈ c.eval (Nat.pair (Encodable.encode q) n) ∧ |p x - r| ≤ (1/2 : ℝ)^n

theorem main : ∀ a b : ℝ, ∃ p : ℝ → ℝ,
  (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p x) ∧ (∫ x in (0 : ℝ)..1, p x) = 1 ∧
  ContDiffOn ℝ ⊤ p (Set.Icc 0 1) ∧ p 0 = a ∧ p 1 = b ∧
  (∀ n : ℕ, 0 < n → iteratedDerivWithin n p (Set.Icc 0 1) 0 = 0 ∧ iteratedDerivWithin n p (Set.Icc 0 1) 1 = 0) ∧ Effective p := by sorry
end OMA.S_mo_51408
