import OMAStatements.S_oeis_a235804

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a235804.R1: the row and column generating functions of the array A(n,k) = n - 2 + k 2^(n-3)

A235804 is the rectangular array `A(n,k) = n - 2 + k * 2^(n-3)`, with row index `n >= 3` and column
index `k >= 0`, read by upward antidiagonals.  The two conjectures in its comments are the two
conjuncts of `main`:

* `H1`: for `n >= 3`, `(Sum_k A(n,k) x^k) * (1 - x)^2 = (n - 2) + (2^(n-3) - (n - 2)) x`.
* `H2`: for `k >= 0`, `(Sum_m A(m+3,k) x^m) * (1 - 2x)(1 - x)^2 = (k + 1) - 2(k + 1)x + k x^2`.

`H1` is the generating function of a row and `H2` that of a column; they are stated as separate
identities of formal power series over `Z` and neither implies the other.
-/

namespace OMA.R_oeis_a235804_R1

open PowerSeries

open OMA.S_oeis_a235804

/-- Step H1: the generating function of row n, for n >= 3 -/
def H1 : Prop :=
  (∀ n : ℕ, 3 ≤ n → PowerSeries.mk (fun k => A n k) * (1 - X) ^ 2 = C ((n : ℤ) - 2) + C (2 ^ (n - 3) - ((n : ℤ) - 2)) * X)

/-- Step H2: the generating function of column k, for k >= 0 -/
def H2 : Prop :=
  (∀ k : ℕ, PowerSeries.mk (fun m => A (m + 3) k) * ((1 - 2 * X) * (1 - X) ^ 2) = C ((k : ℤ) + 1) - C (2 * ((k : ℤ) + 1)) * X + C (k : ℤ) * X ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235804.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a235804_R1
