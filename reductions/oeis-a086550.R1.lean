import OMAStatements.S_oeis_a086550

-- Reduction oeis-a086550.R1 of A086550: Smallest k such that tau(k) - tau(k-1) = n, where tau(k) = number of divisors of k, or 0 if no such number exists.
-- Credit: @dreadloop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 is a finite certificate block: one explicit k per n <= 106, each with tau(k) = tau(k-1) + n.
-- A divisor-count sieve to 10^8 gives a witness for every n in 0..106 and none is missing there;
-- the least witnesses are 3, 2, 6, 50, 12, 36, 24, 400, 48, 1850, 60, 144, 120 for n = 0..12.
-- The step is a finite job: each case needs tau(k) and tau(k-1) for one k, i.e. trial division to
-- sqrt(k) with k below 10^8, so it is a few hundred norm_num / decide cases, not a search.
-- H2 is the tail n > 106, where the sieve no longer supplies witnesses (37 values below 300 already
-- have no witness below 10^8) and the existence of k for every n is the open content.

namespace OMA.R_oeis_a086550_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 106 →
    ∃ k : ℕ, 2 ≤ k ∧ k.divisors.card = (k - 1).divisors.card + n

def H2 : Prop :=
  ∀ n : ℕ, 106 < n →
    ∃ k : ℕ, 2 ≤ k ∧ k.divisors.card = (k - 1).divisors.card + n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086550.main := by
  intro h1 h2 n
  by_cases h : n ≤ 106
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a086550_R1
