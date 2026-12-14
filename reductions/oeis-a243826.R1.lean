import OMAStatements.S_oeis_a243826

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a243826.R1: the step-four recurrence and the closed case n = 2 mod 4 for the maximum clue number

A243826 is the largest number of clues in a symmetric binary `n x n` grid with the two-neighbour
spacing rule of the statement.  The entry states two formulas for that maximum, the two
conjuncts of `main`:

* `H1`: for `n >= 5` other than `7`, `11`, `19`,
  `maximum n = maximum (n - 4) + 4(n - 3)`, less `2` when `n` is `1` or `7` mod `8`.
* `H2`: for `n = 2` mod `4`, `maximum n = 2n((n + 1)/4)`, the closed value on that class.

`H1` is the recurrence in steps of four with its residue-class correction; `H2` is the closed form
on the single class `n = 2 mod 4`.  The exceptions `7`, `11`, `19` are kept as the entry gives them.
-/

namespace OMA.R_oeis_a243826_R1

open OMA.S_oeis_a243826

/-- Step H1: the step-four recurrence with its mod-8 correction -/
def H1 : Prop :=
  (∀ n : ℕ, 5 ≤ n → n ≠ 7 → n ≠ 11 → n ≠ 19 → maximum n = maximum (n - 4) + 4 * (n - 3) - (if n % 8 = 1 ∨ n % 8 = 7 then 2 else 0))

/-- Step H2: the closed value on n = 2 mod 4 -/
def H2 : Prop :=
  (∀ n : ℕ, n % 4 = 2 → maximum n = 2 * n * ((n + 1) / 4))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243826.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a243826_R1
