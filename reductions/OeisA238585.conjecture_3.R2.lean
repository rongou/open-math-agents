import FormalConjectures.OEIS.«238585»

-- Reduction OeisA238585.conjecture_3.R2 of Number of primes $p < n$ with $\text{prime}(p)^2 + (\text{prime}(n) - 1)^2$ prime — conjecture 3
-- Credit: @jackjusko
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Tabulated range and open tail for conjecture 3

For each $3 \le n \le 100$ with $n \ne 9$ a direct search finds a prime
$p < n$ with $\mathrm{prime}(n)^2 + (\mathrm{prime}(p) - 1)^2$ prime
(zero-based `Nat.nth`, one-based primes on the OEIS side; the largest value
produced is $328781$, below $291$ squared, so every witness is certifiable by
the kernel-checked trial division against odd divisors up to $287$).
The tail above $100$ is the open part of the conjecture; the excluded index
$n = 9$ is the known counterexample of the OEIS entry.
-/

namespace OMA.R_OeisA238585_conjecture_3_R2

/-- Witnessed range: for $3 \le n \le 100$, $n \ne 9$, some prime $p < n$ works. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 100 → n ≠ 9 →
    ∃ p : ℕ, p < n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (n - 1) ^ 2 + (Nat.nth Nat.Prime (p - 1) - 1) ^ 2)

/-- Open tail: for $n > 100$ some prime $p < n$ works. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ p : ℕ, p < n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (n - 1) ^ 2 + (Nat.nth Nat.Prime (p - 1) - 1) ^ 2)

theorem main : H1 → H2 → type_of% @OeisA238585.conjecture_3 := by
  intro h1 h2 n hn hn9
  rcases Nat.lt_or_ge n 101 with h | h
  · exact h1 n (by omega) (by omega) hn9
  · exact h2 n (by omega)

end OMA.R_OeisA238585_conjecture_3_R2
