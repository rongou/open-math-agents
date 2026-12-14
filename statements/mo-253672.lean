import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Computing the Moebius function μ

Source: https://mathoverflow.net/questions/253672
Credit: @yhay81

The question asks about the computational complexity of the Möbius function
`μ = ArithmeticFunction.moebius`. We formalize the fundamental arithmetic
identities of the Möbius function:
1. Divisor sum identity: `∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0`
   for all `n : ℕ`.
2. Multiplicativity on coprime integers:
   `Nat.Coprime m n → μ (m * n) = μ m * μ n`.
3. Möbius inversion: for any `f g : ℕ → ℤ`, if `∀ n, ∑ d ∈ n.divisors, f d = g n`,
   then `∀ n, ∑ d ∈ n.divisors, μ d * g (n / d) = f n`.
-/

open scoped ArithmeticFunction.Moebius

namespace OMA.S_mo_253672

theorem main :
    (∀ n : ℕ, ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0) ∧
    (∀ m n : ℕ, Nat.Coprime m n → μ (m * n) = μ m * μ n) ∧
    (∀ (f g : ℕ → ℤ),
      (∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, f d = g n) →
      ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, μ d * g (n / d) = f n) := by
  sorry

end OMA.S_mo_253672
