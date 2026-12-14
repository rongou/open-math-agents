import OMAStatements.S_oeis_a144406

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a144406.R1: the eventual row differences of A144406

A144406 is the array whose row `n` lists the compositions of `k` with no part exceeding `n`.
L. Edson Jeffery's conjecture of Dec 26 2013 says that the difference of two successive rows,
once it becomes nonzero, runs through A045623.  The three conjuncts of `main` are:

* `H1`: rows `n` and `n + 1` agree on the columns `k <= n`.
* `H2`: the difference at column `n + 1 + j` is `A045623(j)`.
* `H3`: the absolute value of that difference tends to `A045623(j)` as `n` grows.

`H1` is where the differences start, `H2` is the exact value on that tail and `H3` is the
limiting form the comment states alongside it.
-/

namespace OMA.R_oeis_a144406_R1

open OMA.S_oeis_a144406

/-- Step H1: rows n and n+1 agree for k <= n -/
def H1 : Prop :=
  (∀ n k : ℕ, 1 ≤ n → k ≤ n → a144406Array (n + 1) k = a144406Array n k)

/-- Step H2: the difference at column n+1+j equals A045623(j) -/
def H2 : Prop :=
  (∀ j : ℕ, ∀ n : ℕ, 1 ≤ n → j ≤ n → a144406Array (n + 1) (n + 1 + j) - a144406Array n (n + 1 + j) = a045623 j)

/-- Step H3: those differences tend to A045623(j) -/
def H3 : Prop :=
  (∀ j : ℕ, Filter.Tendsto (fun n => ((a144406Array (n + 1) (n + 1 + j) : ℤ) - (a144406Array n (n + 1 + j) : ℤ)).natAbs) Filter.atTop (nhds (a045623 j)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a144406.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a144406_R1
