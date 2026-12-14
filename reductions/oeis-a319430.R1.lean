import OMAStatements.S_oeis_a319430

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a319430.R1: the ceiling values and the record positions of A319430

A319430 is the sequence of first differences of the tribonacci representation numbers.  N. J. A.
Sloane's two conjectures of Sep 30 2018 say that its values are exactly the numbers
`ceil(2^k / 7)` and that the records sit at the tribonacci positions.  The four conjuncts of
`main` are:

* `H1`: every term is `ceil(2^k / 7)` for some `k`.
* `H2`: every `ceil(2^k / 7)` occurs as a term.
* `H3`: the positions of new values are exactly the record positions.
* `H4`: the record positions are `0` and the numbers `A000073(j) - 1` with `j >= 6`.

`H1` and `H2` say the value set is exactly the ceiling sequence; `H3` identifies new values with
records, and `H4` locates the records at the tribonacci numbers minus one.
-/

namespace OMA.R_oeis_a319430_R1

open OMA.S_oeis_a319430

/-- Step H1: every term is a ceiling of 2^k / 7 -/
def H1 : Prop :=
  (∀ n : ℕ, ∃ k : ℕ, a n = ⌈(2 : ℚ) ^ k / 7⌉₊)

/-- Step H2: every ceiling of 2^k / 7 occurs as a term -/
def H2 : Prop :=
  (∀ k : ℕ, ∃ n : ℕ, a n = ⌈(2 : ℚ) ^ k / 7⌉₊)

/-- Step H3: new values are exactly the records -/
def H3 : Prop :=
  (∀ n : ℕ, (∀ m : ℕ, m < n → a m ≠ a n) ↔ (∀ m : ℕ, m < n → a m < a n))

/-- Step H4: the records are 0 and A000073(j) - 1 for j >= 6 -/
def H4 : Prop :=
  (∀ n : ℕ, (∀ m : ℕ, m < n → a m < a n) ↔ (n = 0 ∨ ∃ j : ℕ, 6 ≤ j ∧ n + 1 = trib j))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a319430.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a319430_R1
