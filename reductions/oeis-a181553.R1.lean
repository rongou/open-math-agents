import OMAStatements.S_oeis_a181553
import Mathlib

/-!
Reduction of OEIS A181553.

Zhi-Wei Sun stated four claims about a(n), the coefficient of x^n in (x^2 + 98x + 1)^n.
They are independent: a Ramanujan-type 1/pi series, a divisibility of truncated sums,
and two supercongruences modulo p^2. Each is a separate lemma.
-/

namespace OMA.R_oeis_a181553_R1

open OMA.S_oeis_a181553

/-- The series equals 70 * sqrt(21) / (9 * pi). -/
def H1 : Prop :=
  HasSum (fun k : ℕ => (40 * k + 3 : ℝ) * a k * c k / 112 ^ (2 * k))
    (70 * Real.sqrt 21 / (9 * Real.pi))

/-- 2n(2n+1) binomial(2n, n) divides the truncated sum, for every n at least 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (2 * n * (2 * n + 1) * (2 * n).choose n) ∣
      ∑ k ∈ Finset.range n, (40 * k + 3) * a k * c k * 112 ^ (2 * (n - 1 - k))

/-- Supercongruence modulo p^2 for primes other than 2 and 7. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 7 →
    ModEqQ (∑ k ∈ Finset.range p, (40 * k + 3 : ℚ) * a k * c k / 112 ^ (2 * k))
      ((p : ℚ) * jacobiSym (-21) p * (5 - 2 * jacobiSym (-2) p)) (p ^ 2)

/-- Supercongruence modulo p^2 when p = x^2 + 2 y^2 and p is 1 or 3 mod 8. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 2 * y ^ 2 →
    ModEqQ (∑ k ∈ Finset.range p, (a k : ℚ) * c k / 112 ^ (2 * k))
      ((jacobiSym 7 p : ℚ) * (4 * (x : ℚ) ^ 2 - 2 * p)) (p ^ 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a181553.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a181553_R1
