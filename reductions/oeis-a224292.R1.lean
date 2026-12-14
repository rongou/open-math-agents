import OMAStatements.S_oeis_a224292

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a224292.R1: the two recurrences and the generating function of A224292

A224292 counts the permutations of length `n` that avoid 1234 and contain exactly one 1243.
The entry's three exact conjectures are the three conjuncts of `main`:

* `H1`: Pedro Ferreira Pereira's D-finite recurrence, from `n >= 4`.
* `H2`: Vaclav Kotesovec's recurrence, from `n >= 3`.
* `H3`: Pereira's generating function, with the square root `S` of `1 - 6x + x^2` and constant
  term 1, multiplied across by `8x^2`.

`H1` and `H2` are recurrences of different shapes; `H3` is the closed form.  The asymptotic
conjecture of the entry is not part of `main` and is not stated here.
-/

namespace OMA.R_oeis_a224292_R1

open PowerSeries

open OMA.S_oeis_a224292

/-- Step H1: the D-finite recurrence from n >= 4 -/
def H1 : Prop :=
  (∀ n : ℕ, 4 ≤ n → 3 * ((n : ℤ) + 2) * ((n : ℤ) - 4) * a n - (17 * (n : ℤ) ^ 2 - 58 * n + 75) * a (n - 1) - 3 * ((n : ℤ) ^ 2 - 8 * n + 18) * a (n - 2) + ((n : ℤ) - 3) * ((n : ℤ) - 5) * a (n - 3) = 0)

/-- Step H2: Kotesovec's recurrence from n >= 3 -/
def H2 : Prop :=
  (∀ n : ℕ, 3 ≤ n → ((n : ℤ) - 4) * ((n : ℤ) + 2) * (14 * (n : ℤ) - 37) * a n = 6 * (14 * (n : ℤ) ^ 3 - 86 * n ^ 2 + 185 * n - 140) * a (n - 1) - ((n : ℤ) - 4) * ((n : ℤ) - 2) * (14 * (n : ℤ) - 23) * a (n - 2))

/-- Step H3: the generating function with the square root of 1 - 6x + x^2 -/
def H3 : Prop :=
  (∀ S : PowerSeries ℚ, S ^ 2 = 1 - 6 * X + X ^ 2 → constantCoeff S = 1 → 8 * X ^ 2 * (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = (1 - 10 * X + 29 * X ^ 2 - 24 * X ^ 3 + 4 * X ^ 4) - (1 - 7 * X + 12 * X ^ 2 - 4 * X ^ 3) * S)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a224292.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a224292_R1
