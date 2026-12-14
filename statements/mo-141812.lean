import Mathlib

/-!
# Existence of a Kac algebra for a given fusion ring in a particular class

Source: https://mathoverflow.net/questions/141812
Credit: @pankajarm

What is stated: the post lists necessary conditions on a type (1, d_2, ..., d_r) with
n = sum of d_i^2 (Frobenius type hypothesis d_i divides n; n not of the form p^a q^b or pqr;
d_2 at least 3; at least three different dimensions; gcd of d_2, ..., d_r equal to 1) and says
it asks about the finiteness of the number of such types for a fixed rank. We state that
already in rank 3 there are infinitely many such types (1, a, b).
Reading choices: a rank 3 type is (1, a, b) with 1 < a < b (three different dimensions, so
increasing strictly), n = 1 + a^2 + b^2; p, q, r range over primes, exponents over naturals.
Asks left out: the existence of a Kac algebra realizing a given fusion ring of such a type.
How it is settled: proved; (a, b) = (F(30j+15), F(30j+17)) (Fibonacci) satisfy
1 + a^2 + b^2 = 3ab, and 610 = F(15) divides a, so 2, 3, 5, 61 all divide n.
-/

namespace OMA.S_mo_141812

/-- Rank-3 types `(1, a, b)` satisfying the Frobenius type hypothesis and the four conditions. -/
def GoodType (a b : ℕ) : Prop :=
  3 ≤ a ∧ a < b ∧ Nat.gcd a b = 1 ∧
  a ∣ 1 + a ^ 2 + b ^ 2 ∧ b ∣ 1 + a ^ 2 + b ^ 2 ∧
  (¬ ∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧ 1 + a ^ 2 + b ^ 2 = p ^ i * q ^ j) ∧
  (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 1 + a ^ 2 + b ^ 2 = p * q * r)

theorem main : {x : ℕ × ℕ | GoodType x.1 x.2}.Infinite := by sorry

end OMA.S_mo_141812
