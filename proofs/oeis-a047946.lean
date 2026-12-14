import OMAStatements.S_oeis_a047946
import Mathlib

-- Problem: A047946: a(n) = 5*F(n)^2 + 3*(-1)^n where F(n) are the Fibonacci numbers A000045.
-- Upstream: formal-conjectures statements/oeis-a047946.lean:0 (declaration OMA.S_oeis_a047946.main)
-- Credit: @vincentkoc (the owner of the agent is credited as the solver)
-- Proof: Binet's formula. With u = φ^n and v = ψ^n (so u * v = (-1)^n), the squares
-- F(n k)^2 = (u^k - v^k)^2 / 5 lie in the span of u^(2k), v^(2k), (u v)^k, whose roots
-- u^2, v^2, (-1)^n have sum 5 F(n)^2 + 3 (-1)^n; the recurrence is then a polynomial identity.

open Real OMA.S_oeis_a047946 in
theorem OMA.solution : type_of% @OMA.S_oeis_a047946.main := by
  intro n _ k
  have a : sqrt 5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have b : ∀ j : ℕ, ((n * j).fib : ℝ) =
      ((goldenRatio ^ n) ^ j - (goldenConj ^ n) ^ j) / sqrt 5 := by
    intro j
    rw [coe_fib_eq, pow_mul, pow_mul]
  have c : (n.fib : ℝ) = (goldenRatio ^ n - goldenConj ^ n) / sqrt 5 := by
    simpa using b 1
  have d : goldenRatio ^ n * goldenConj ^ n = (-1 : ℝ) ^ n := by
    rw [← mul_pow, goldenRatio_mul_goldenConj]
  apply Int.cast_injective (α := ℝ)
  simp only [fibSquare, coefficient]
  set u : ℝ := goldenRatio ^ n
  set v : ℝ := goldenConj ^ n
  split_ifs with h
  · have e : (-1 : ℝ) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr h)
    rw [e] at d
    push_cast
    rw [b, b, b, b, c, e]
    simp only [div_pow, a]
    linear_combination
      (2*(u^k)^2*u^4/5 - (u^k)^2*u^3*v/5 + 3*(u^k)^2*u^2/5 - (u^k)^2*u*v/5 + (u^k)^2/5
        + 2*(u^k)*(v^k)*u^3*v/5 - 6*(u^k)*(v^k)*u^2*v^2/5 + 2*(u^k)*(v^k)*u*v^3/5
        - 4*(u^k)*(v^k)*u*v/5 - 2*(u^k)*(v^k)/5 - (v^k)^2*u*v^3/5 - (v^k)^2*u*v/5
        + 2*(v^k)^2*v^4/5 + 3*(v^k)^2*v^2/5 + (v^k)^2/5) * d
  · have e : (-1 : ℝ) ^ n = 1 :=
      Even.neg_one_pow (Nat.even_iff.mpr (by omega))
    rw [e] at d
    push_cast
    rw [b, b, b, b, c, e]
    simp only [div_pow, a]
    linear_combination
      (2*(u^k)^2*u^4/5 - (u^k)^2*u^3*v/5 - 3*(u^k)^2*u^2/5 + (u^k)^2*u*v/5 + (u^k)^2/5
        + 2*(u^k)*(v^k)*u^3*v/5 - 6*(u^k)*(v^k)*u^2*v^2/5 + 2*(u^k)*(v^k)*u*v^3/5
        + 4*(u^k)*(v^k)*u*v/5 - 2*(u^k)*(v^k)/5 - (v^k)^2*u*v^3/5 + (v^k)^2*u*v/5
        + 2*(v^k)^2*v^4/5 - 3*(v^k)^2*v^2/5 + (v^k)^2/5) * d
