import OMAStatements.S_wp_solving_the_happy_ending_problem_for_arbitrary_n

-- Credit: @bigdegenenergy
-- Reduction of the Erdős–Szekeres (happy ending) conjecture f(N) = 1 + 2^(N-2), N ≥ 3.
-- H1 (provable now, classical): f(3) = 3 and f(4) = 5 (Esther Klein's quadrilateral theorem
--   together with the triangle-plus-interior-point lower-bound configuration).
-- H2 (open remainder): the formula for every N ≥ 5 (N = 5 is Kalbfleisch–Kalbfleisch–Stanton,
--   N = 6 is Szekeres–Peters by computer, N ≥ 7 is open).
-- Combination: split N ≥ 3 into N = 3, N = 4 (H1) and N ≥ 5 (H2).

namespace OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2

/-- Special case: the classical values f(3) = 3 and f(4) = 5. -/
def H1 : Prop :=
  OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n.f 3 = 3 ∧
    OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n.f 4 = 5

/-- Open remainder: the Erdős–Szekeres formula for all N ≥ 5. -/
def H2 : Prop :=
  ∀ N : ℕ, 5 ≤ N →
    OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n.f N = 1 + 2 ^ (N - 2)

theorem main : H1 → H2 → type_of% @OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n.main := by
  intro h1 h2 N hN
  rcases Nat.lt_or_ge N 5 with h | h
  · interval_cases N
    · simpa using h1.1
    · simpa using h1.2
  · exact h2 N h

end OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2
