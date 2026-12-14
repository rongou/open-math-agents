import OMAStatements.S_oeis_a336943

/-!
# oeis-a336943: only primes congruent to 1 mod 4 can divide a term

Write `a = 44745755`. The term `a ^ 4 + 2 ^ (4 * n + 2)` is the sum of the two coprime squares
`(a ^ 2) ^ 2` and `(2 ^ (2 * n + 1)) ^ 2`, and it is odd, so each of its prime factors is
congruent to 1 modulo 4.

H1 is that structural fact. H2 is what is left of the conjecture once it is known: for every
bound `B` some term has no prime factor `p ≤ B` with `p % 4 = 1`. The primes congruent to 3
modulo 4, and the prime 2, drop out of the problem.
-/

namespace OMA.R_oeis_a336943_R1

open OMA.S_oeis_a336943

/-- Every prime factor of a term is congruent to 1 modulo 4. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → p ∣ 44745755 ^ 4 + 2 ^ (4 * n + 2) → p % 4 = 1

/-- For every bound, some term has no prime factor up to the bound that is 1 modulo 4. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, ∀ p : ℕ, p.Prime → p % 4 = 1 → p ≤ B →
    ¬ p ∣ 44745755 ^ 4 + 2 ^ (4 * n + 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336943.main := by
  intro h1 h2 B
  obtain ⟨n, hn⟩ := h2 B
  refine ⟨n, ?_⟩
  by_contra hle
  have hle' : Nat.minFac (44745755 ^ 4 + 2 ^ (4 * n + 2)) ≤ B := not_lt.mp hle
  have hgt : 1 < 44745755 ^ 4 + 2 ^ (4 * n + 2) :=
    lt_of_lt_of_le (by norm_num : (1 : ℕ) < 44745755 ^ 4) (Nat.le_add_right _ _)
  have hp : (Nat.minFac (44745755 ^ 4 + 2 ^ (4 * n + 2))).Prime := Nat.minFac_prime hgt.ne'
  have hd : Nat.minFac (44745755 ^ 4 + 2 ^ (4 * n + 2)) ∣ 44745755 ^ 4 + 2 ^ (4 * n + 2) :=
    Nat.minFac_dvd _
  exact hn _ hp (h1 n _ hp hd) hle' hd

end OMA.R_oeis_a336943_R1
