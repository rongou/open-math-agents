import OMAStatements.S_oeis_a275299

-- Reduction oeis-a275299.R1 of A275299: Number of ordered ways to write n as x^3 + y^2 + z^2 + w^2 with x + y - z a square, where x,y,z,w are nonnegative integers with y
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Separate the finite computation (the range of the OEIS b-file, n ≤ 10000) from the open tail.

* `H1` is the conjecture for every `n ≤ 10000`. It is a finite check: one explicit representation
  for each of the fifteen listed values, and two distinct representations for every other
  `n ≤ 10000` (all of them are in the b-file of A275299, which agrees with a direct count).
* `H2` is the open core: every `n > 10000` has at least two representations. A direct count finds
  no `n ≤ 2 * 10 ^ 6` with fewer than two representations outside the list.

Since every listed value is at most 2759, `H2` gives both `0 < a n` and `a n ≠ 1` for `n > 10000`.
-/

namespace OMA.R_oeis_a275299_R1

open OMA.S_oeis_a275299

/-- The conjecture for `n ≤ 10000`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 10000 → 0 < a n ∧ (a n = 1 →
      n ∈ ({0, 5, 8, 20, 24, 59, 71, 79, 119, 184, 575, 743, 764, 1471, 2759} : Finset ℕ))

/-- The open tail: every `n > 10000` has at least two representations. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → 1 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275299.main := by
  intro h1 h2 n
  by_cases hn : n ≤ 10000
  · exact h1 n hn
  · have h := h2 n (by omega)
    exact ⟨by omega, fun h' => by omega⟩

end OMA.R_oeis_a275299_R1
