import OMAReductions.R_oeis_a181553_R1

-- Reduction oeis-a181553.R1.H2.R1 of step oeis-a181553.R1.H2 (divisibility 2n(2n+1)C(2n,n) | S(n))
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- By the prime-power criterion of divisibility the step follows from the prime-local statements
-- p^k | 2n(2n+1)C(2n,n) -> p^k | S(n). The primes 2 and 7 (which divide 112) are elementary
-- (recursion 4(2n+3)q(n+1) = 2n*112^2*q(n) + (40n+3)Cat(2n)a(n) with q = S/d, Kummer carries);
-- all other primes need a localised certificate on a CM K3 surface.

namespace OMA.R_oeis_a181553_R1_H2_R1

open OMA.S_oeis_a181553

/-- The prime 2. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 2 ^ k ∣ 2 * n * (2 * n + 1) * (2 * n).choose n →
    2 ^ k ∣ ∑ j ∈ Finset.range n, (40 * j + 3) * a j * c j * 112 ^ (2 * (n - 1 - j))

/-- The prime 7. -/
def H2 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 7 ^ k ∣ 2 * n * (2 * n + 1) * (2 * n).choose n →
    7 ^ k ∣ ∑ j ∈ Finset.range n, (40 * j + 3) * a j * c j * 112 ^ (2 * (n - 1 - j))

/-- All primes other than 2 and 7. -/
def H3 : Prop :=
  ∀ p n k : ℕ, p.Prime → p ≠ 2 → p ≠ 7 → 2 ≤ n → p ^ k ∣ 2 * n * (2 * n + 1) * (2 * n).choose n →
    p ^ k ∣ ∑ j ∈ Finset.range n, (40 * j + 3) * a j * c j * 112 ^ (2 * (n - 1 - j))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a181553_R1.H2 := by
  intro h1 h2 h3 n hn
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases h2' : p = 2
  · subst h2'
    exact h1 n k hn hk
  · by_cases h7 : p = 7
    · subst h7
      exact h2 n k hn hk
    · exact h3 p n k hp h2' h7 hn hk

end OMA.R_oeis_a181553_R1_H2_R1
