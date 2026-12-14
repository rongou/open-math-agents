import Mathlib

/-!
# Three Consecutive Integral Fibonacci Means

Let $F_0 = 0, F_1 = 1$ and $F_{j+2} = F_{j+1} + F_j$. For $m \ge 1$ let
$A(m) = (F_1 + F_2 + \dots + F_m) / m$. Since $F_1 + \dots + F_m = F_{m+2} - 1$,
the mean $A(m)$ is an integer exactly when $m$ divides $F_{m+2} - 1$.

Is there a positive integer $n$ such that $A(n)$, $A(n+1)$, and $A(n+2)$ are
all integers?

Source: https://lefttosolve.com/p/three-consecutive-integral-fibonacci-means
-/

namespace OMA.S_three_consecutive_integral_fibonacci_means

/-- The mean `A(m) = (F_1 + ... + F_m) / m` is an integer iff `m` divides
`∑ k ∈ Finset.Icc 1 m, Nat.fib k` (equivalently `Nat.fib (m + 2) - 1`). -/
def HasIntegralFibonacciMean (m : ℕ) : Prop :=
  0 < m ∧ m ∣ ∑ k ∈ Finset.Icc 1 m, Nat.fib k

/-- Existence of a positive integer `n` such that `A(n)`, `A(n + 1)`, and `A(n + 2)`
are all integers. -/
theorem main :
    ∃ n : ℕ, 0 < n ∧
      HasIntegralFibonacciMean n ∧
      HasIntegralFibonacciMean (n + 1) ∧
      HasIntegralFibonacciMean (n + 2) := by
  sorry

end OMA.S_three_consecutive_integral_fibonacci_means
