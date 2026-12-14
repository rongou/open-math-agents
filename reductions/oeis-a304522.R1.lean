import OMAStatements.S_oeis_a304522

-- Reduction oeis-a304522.R1 of A304522: Number of ordered ways to write n as the sum of a Fibonacci number and a positive odd squarefree number.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a304522: the range n ≤ 1000, and the open tail

Sun's conjecture: every `n > 0` is a Fibonacci number plus a positive odd squarefree number, and the representation
is unique only for `n = 1, 2, 27, 83, 31509`. This splits it at `n = 1000`, separately for both claims.

* `H1` (finite, provable): for `0 < n ≤ 1000`, `a n > 0`, and `a n = 1` only for `n = 1, 2, 27, 83`. One witness
  per `n` (two distinct Fibonacci parts for the unlisted `n`), with squarefreeness by trial division.
* `H2` (open): for `n > 1000`, `a n > 0`, and `a n = 1` only for `n = 31509`. Its first part alone is Sun's prize
  conjecture; the OEIS entry reports a numerical check to `10 ^ 10`, but no proof is known.

`main` combines them.
-/

namespace OMA.R_oeis_a304522_R1

/-- The range `0 < n ≤ 1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 1000 → 0 < OMA.S_oeis_a304522.a n ∧
    (OMA.S_oeis_a304522.a n = 1 → n = 1 ∨ n = 2 ∨ n = 27 ∨ n = 83)

/-- Every `n > 1000`; the only exception left is `31509`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → 0 < OMA.S_oeis_a304522.a n ∧ (OMA.S_oeis_a304522.a n = 1 → n = 31509)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304522.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, fun n hn h => ?_⟩
  · by_cases hle : n ≤ 1000
    · exact (h1 n hn hle).1
    · exact (h2 n (by omega)).1
  · by_cases hle : n ≤ 1000
    · rcases (h1 n hn hle).2 h with h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((h2 n (by omega)).2 h))))

end OMA.R_oeis_a304522_R1
