import OMAStatements.S_oeis_a260040

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a260040.R1: Mathar's two diagonals of the twin-tree-rooted map triangle

A260040 is the triangle `T(n,k)` of twin-tree-rooted maps with `n` edges whose root bond contains
`k` edges.  R. J. Mathar's two diagonal conjectures of Jul 22 2015 are the two conjuncts of
`main`:

* `H1`: `T(n, n-2) = n(n+2)` for `n >= 2` (A005563).
* `H2`: `T(n, n-3) = (n+1)n(5n^2+7n+6)/12` for `n >= 3`.

Both are exact polynomial values on one diagonal of the triangle.  They are independent: the
second is two columns further out than the first.
-/

namespace OMA.R_oeis_a260040_R1

open OMA.S_oeis_a260040

/-- Step H1: the diagonal T(n, n-2) = n(n+2) -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → T n (n - 2) = (n : ℚ) * ((n : ℚ) + 2))

/-- Step H2: the diagonal T(n, n-3) = (n+1)n(5n^2+7n+6)/12 -/
def H2 : Prop :=
  (∀ n : ℕ, 3 ≤ n → T n (n - 3) = ((n : ℚ) + 1) * (n : ℚ) * (5 * (n : ℚ) ^ 2 + 7 * (n : ℚ) + 6) / 12)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260040.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a260040_R1
