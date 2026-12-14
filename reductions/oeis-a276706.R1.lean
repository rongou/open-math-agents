import OMAStatements.S_oeis_a276706

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a276706.R1: the recurrence, closed form and generating function for the record indices of A249860

A276706 lists the indices of records in A249860, where `A249860(n) = lcm(n + 3, n - 3)`.  The three
conjectures of its formula section are the three conjuncts of `main`:

* `H1`: `a(n) = a(n-1) + a(n-2) - a(n-3)` for `n > 3`.
* `H2`: `2 a(n) = 6n - 27 - (-1)^n` for `n > 6`, the closed form with the division cleared.
* `H3`: the generating function with the denominator cleared in `PowerSeries Z`.

`H1` is the recurrence, `H2` the closed form it solves, and `H3` the generating function as
`Sum_{n >= 1} a(n) x^n`.  The record indexing is the entry's own: `a(n)` is the `n`-th record index
in the strict comparison of the entry's PARI program.
-/

namespace OMA.R_oeis_a276706_R1

open PowerSeries

open OMA.S_oeis_a276706

/-- Step H1: the recurrence from n > 3 -/
def H1 : Prop :=
  (∀ n : ℕ, 3 < n → (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3))

/-- Step H2: the closed form with the division by 2 cleared -/
def H2 : Prop :=
  (∀ n : ℕ, 6 < n → 2 * (a n : ℤ) = 6 * n - 27 - (-1) ^ n)

/-- Step H3: the generating function in PowerSeries Z -/
def H3 : Prop :=
  mk (fun n => if n = 0 then 0 else (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X)) = (X * (1 + X + X ^ 2 - X ^ 4 + X ^ 7 + 3 * X ^ 8) : PowerSeries ℤ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a276706.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a276706_R1
