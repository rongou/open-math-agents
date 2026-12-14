import OMAStatements.S_oeis_a328556

-- Reduction oeis-a328556.R1 of A328556: Expansion of Product_{p prime, k>=1} (1 - x^(p^k)).
-- Credit: @g-wimmer
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

-- Exact arithmetic (mine, DP over the finite product of (1 - x^m) over prime powers m <= n,
-- coefficients matched against the published data 1, 0, -1, -1, -1, 0, 1, 1, 0, 0, 1, 1):
-- the zeros of a(n) for n <= 3000 are exactly the 38 numbers written in H1, the last being 340,
-- and there are no zeros in 341..3000. So H1 (the exact zero set), H2 (the finite slice of the tail)
-- and H3 (the analytic tail beyond 10^5) are consistent with all data; each is strictly stronger
-- than the conjuncts the target asks, and the target's third conjunct (a count) is recovered from
-- H1 by computing the cardinality of an explicit Finset.

namespace OMA.R_oeis_a328556_R1

-- The zero set is written as an explicit Finset literal (the linter allows only the H definitions to
-- be declared, so it is not a separate def). Set.ncard of a coerced Finset reduces to Finset.card,
-- which decide closes: the count 38 and the membership of 340 are machine-checked, not asserted.
def H1 : Prop := {n : ℕ | OMA.S_oeis_a328556.a n = 0} =
  (({1, 5, 8, 9, 13, 18, 19, 22, 24, 25, 26, 27, 28, 29, 32, 36, 42, 47, 50, 52, 54, 56, 57, 62, 64,
     67, 78, 100, 101, 103, 106, 118, 130, 136, 142, 155, 221, 340} : Finset ℕ) : Set ℕ)

def H2 : Prop := ∀ n : ℕ, 340 < n ∧ n < 100000 → OMA.S_oeis_a328556.a n ≠ 0

def H3 : Prop := ∀ n : ℕ, 100000 ≤ n → OMA.S_oeis_a328556.a n ≠ 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a328556.main := by
  intro h1 h2 h3
  refine ⟨?zero340, ?tail, ?count⟩
  · -- a 340 = 0, from the exact zero set
    have hm : (340 : ℕ) ∈
      (({1, 5, 8, 9, 13, 18, 19, 22, 24, 25, 26, 27, 28, 29, 32, 36, 42, 47, 50, 52, 54, 56, 57, 62,
         64, 67, 78, 100, 101, 103, 106, 118, 130, 136, 142, 155, 221, 340} : Finset ℕ) : Set ℕ) := by
      decide
    rw [← h1] at hm
    exact hm
  · -- the tail: finite slice from H2, analytic slice from H3
    intro n hn
    by_cases hsmall : n < 100000
    · exact h2 n ⟨hn, hsmall⟩
    · exact h3 n (by omega)
  · -- the count: rewrite the zero set to an explicit Finset and compute its cardinality
    rw [h1]
    rw [Set.ncard_coe_finset]
    decide

end OMA.R_oeis_a328556_R1
