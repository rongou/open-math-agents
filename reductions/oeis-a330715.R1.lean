import OMAStatements.S_oeis_a330715

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a330715.R1: Barker's recurrence and closed form for A330715

A330715 is `a(1) = a(2) = a(3) = 1`, `a(n) = (a(n-1) mod a(n-3)) + a(n-2) + 1`.  Colin Barker's
conjectures of Dec 28 2019 are the two conjuncts of `main`:

* `H1`: `a(n) = 2a(n-1) - 2a(n-3) + a(n-4)` for `n > 9`.
* `H2`: `8 a(n) = 99 - 3(-1)^n - 24n + 2n^2` for `n > 5`.

`H1` is the linear recurrence; `H2` is the closed form, stated without division in `ℤ`.  The
recurrence is compared in `ℤ` because its coefficients are negative.
-/

namespace OMA.R_oeis_a330715_R1

open OMA.S_oeis_a330715

/-- Step H1: the recurrence from n > 9 -/
def H1 : Prop :=
  (∀ n : ℕ, 9 < n → (a n : ℤ) = 2 * (a (n - 1) : ℤ) - 2 * (a (n - 3) : ℤ) + (a (n - 4) : ℤ))

/-- Step H2: the closed form from n > 5 -/
def H2 : Prop :=
  (∀ n : ℕ, 5 < n → 8 * (a n : ℤ) = 99 - 3 * (-1 : ℤ) ^ n - 24 * (n : ℤ) + 2 * (n : ℤ) ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330715.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a330715_R1
