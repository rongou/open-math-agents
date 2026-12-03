import FormalConjectures.OEIS.«238585»

-- Reduction OeisA238585.conjecture_4.R2 of Number of primes $p < n$ with $\text{prime}(p)^2 + (\text{prime}(n) - 1)^2$ prime — conjecture 4
-- Credit: @jackjusko
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Tabulated range and open tail for conjecture 4

For each $4 \le n \le 100$ a direct search finds a prime $p < n$ with
$\mathrm{prime}(p) + \mathrm{prime}(n) + 1$ prime (one-based primes; the largest
value produced is $563$, so every witness is certifiable by trial division
below $24$). The tail above $100$ is the open part of the conjecture.
-/

namespace OMA.R_OeisA238585_conjecture_4_R2

/-- Witnessed range: for $4 \le n \le 100$ some prime $p < n$ works. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 100 →
    ∃ p : ℕ, p < n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (p - 1) + Nat.nth Nat.Prime (n - 1) + 1)

/-- Open tail: for $n > 100$ some prime $p < n$ works. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ p : ℕ, p < n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (p - 1) + Nat.nth Nat.Prime (n - 1) + 1)

theorem main : H1 → H2 → type_of% @OeisA238585.conjecture_4 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with h | h
  · exact h1 n (by omega) (by omega)
  · exact h2 n (by omega)

end OMA.R_OeisA238585_conjecture_4_R2
