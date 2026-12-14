import OMAStatements.S_oeis_a114698

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a114698.R1: the generating function and recurrence for the trace of the inverse cube of min(i,j)

A114698 is the trace of `M(n)^(-3)` where `M(n)` is the `n x n` matrix `m(i,j) = min(i,j)`.
L. Edson Jeffery's conjectures of Jan 21 2012, written with the terms renumbered from `0`, are the
two conjuncts of `main`:

* `H1`: `(Sum_k a(k+1) x^k) * (1 - x)^2 = 1 + 16x + 3x^2` over `Q`.
* `H2`: `a(k+1) = 2a(k) - a(k-1)` for `k >= 3`.

`H1` is the generating function in the offset `1` of the sequence, with the terms of the conjecture
renumbered; `H2` is the recurrence at the range where it holds, `k >= 3`, which is the corrected
form of the conjecture's `n > 1`.  Nothing is weakened: the two are the parts the entry records.
-/

namespace OMA.R_oeis_a114698_R1

open PowerSeries

open OMA.S_oeis_a114698

/-- Step H1: the generating function (1 + 16x + 3x^2)/(1-x)^2 -/
def H1 : Prop :=
  (PowerSeries.mk (fun k => (a (k + 1) : ℚ)) * (1 - X) ^ 2 = 1 + 16 * X + 3 * X ^ 2)

/-- Step H2: the recurrence for k >= 3 -/
def H2 : Prop :=
  (∀ k : ℕ, 3 ≤ k → a (k + 1) = 2 * a k - a (k - 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a114698.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a114698_R1
