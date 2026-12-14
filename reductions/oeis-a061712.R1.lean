import OMAStatements.S_oeis_a061712

-- Reduction oeis-a061712.R1 of A061712: Smallest prime with Hamming weight n (i.e., with exactly n 1's when written in binary).
-- Credit: @dreadloop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 is a finite certificate block: one explicit prime per weight 1 <= n <= 200, each below 2^(n+3).
-- Existence was checked here by Miller-Rabin for every n <= 200; samples: n = 1, 2, 3, 4, 5, 6, 7 have
-- 2, 3, 7, 71, 179, 467, 941. The step itself is a finite norm_num / decide job with Lucas certificates,
-- the same shape as the merged A187757 witness primes, so it is a few hundred cases, not a search.
-- H2 is the tail n > 200, where the constant 3 in 2^(n+3) is the whole difficulty: Drmota-Mauduit-Rivat
-- give existence of a prime of every large weight, but with no explicit bound of this size.

namespace OMA.R_oeis_a061712_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 200 →
    ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a061712.hammingWeight p = n ∧ p < 2 ^ (n + 3)

def H2 : Prop :=
  ∀ n : ℕ, 200 < n →
    ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a061712.hammingWeight p = n ∧ p < 2 ^ (n + 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a061712.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 200
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a061712_R1
