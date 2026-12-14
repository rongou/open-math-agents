import OMAStatements.S_oeis_a387865

-- Reduction oeis-a387865.R2 of A387865: Number of ways to write 2*n as p + p' + q, where p is a prime, p' is the first prime after p, and q is a practical number.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1: a practical-number lemma (2^a * m is practical for odd m ≤ 2^(a+1)); proof idea:
--   x = m * (x / m) + x % m, write x / m ≤ 2^a in binary on the divisors 2^i * m and
--   x % m < 2^(a+1) in binary on the divisors 2^j; the two sets are disjoint since m is odd.
-- H2: the additive core with an explicit, decidable family of practical numbers (no IsPractical):
--   checked by a C search for all 4 < n ≤ 3*10^7 (least prime p needed is at most 355697).
-- H1 is fully proved (binary digits, Nat.bitIndices); proof to be submitted as R2.H1.

namespace OMA.R_oeis_a387865_R2

open OMA.S_oeis_a387865

/-- Practical-number lemma: `2^a * m` is practical for odd `m ≤ 2^(a+1)`. -/
def H1 : Prop := ∀ a m : ℕ, Odd m → m ≤ 2 ^ (a + 1) → IsPractical (2 ^ a * m)

/-- Additive core: every `2n ≥ 10` is `p + p' + 2^a * m` with `p < p'` consecutive primes and
odd `m ≤ 2^(a+1)`. -/
def H2 : Prop := ∀ n : ℕ, 4 < n → ∃ p p' a m : ℕ,
  IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387865.main := by
  intro h1 h2 n hn
  obtain ⟨p, p', a, m, hp, hm, hle, hsum⟩ := h2 n hn
  exact ⟨p, p', 2 ^ a * m, hp, h1 a m hm hle, hsum⟩

end OMA.R_oeis_a387865_R2
