import OMAStatements.S_oeis_a271914

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a271914.R1: four bounds for the no-isosceles-triangle point sets

A271914 is the maximal number `T(n,k)` of points in an `n x k` grid with no three of them forming
an isosceles triangle.  The entry's four conjectures are the four conjuncts of `main`:

* `H1`: `T(n,k) <= n + k - 1`.
* `H2`: the main diagonal is `T(n,n) = 2n - 2` for `n > 1`.
* `H3`: for `n > 4`, `T(n,3) = n + 1` for odd `n` and `T(n,3) = n + 2` for even `n`
  (Chai Wah Wu, Nov 2016).
* `H4`: for even `n` and `k >= 2n`, `T(n,k) <= n + k - 2`.

`H1` is the general upper bound, `H2` the diagonal value, `H3` the third column and `H4` the
improved bound on the even rows far out.  Each is a separate claim about the same array.
-/

namespace OMA.R_oeis_a271914_R1

open OMA.S_oeis_a271914

/-- Step H1: the bound T(n,k) <= n + k - 1 -/
def H1 : Prop :=
  (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → T n k ≤ n + k - 1)

/-- Step H2: the diagonal T(n,n) = 2n - 2 for n > 1 -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → T n n = 2 * n - 2)

/-- Step H3: the third column: n + 1 for odd n, n + 2 for even n -/
def H3 : Prop :=
  (∀ n : ℕ, 4 < n → (Odd n → T n 3 = n + 1) ∧ (Even n → T n 3 = n + 2))

/-- Step H4: the improved bound n + k - 2 for even n and k >= 2n -/
def H4 : Prop :=
  (∀ n k : ℕ, 1 ≤ n → Even n → 2 * n ≤ k → T n k ≤ n + k - 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a271914.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a271914_R1
