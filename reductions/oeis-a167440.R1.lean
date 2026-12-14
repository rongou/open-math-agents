import OMAStatements.S_oeis_a167440

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a167440.R1: Orlovsky's Gegenbauer sequence: closed form, recurrence and generating function

A167440 is `5 * GegenbauerC[5, 2^(n-1)]`, the fifth renormalised Gegenbauer polynomial evaluated at
the powers of two.  Colin Barker's conjectures of Oct 27 2014 are the three conjuncts of `main`:

* `H1`: `a(n) = 2^n (5 - 5 * 4^n + 16^n)` for `n >= 1`.
* `H2`: `a(n) = 42a(n-1) - 336a(n-2) + 512a(n-3)` for `n >= 4`.
* `H3`: the generating function, stated as the series `Sum_{n >= 1} a(n) x^n` equal to the rational
  function `G`.

`H1` is the closed form, `H2` the order-three recurrence with constant coefficients, and `H3` the
generating function as a formal series.  The values are taken in `Q`.
-/

namespace OMA.R_oeis_a167440_R1

open Polynomial

open OMA.S_oeis_a167440

/-- Step H1: the closed form 2^n (5 - 5*4^n + 16^n) -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → a n = 2 ^ n * (5 - 5 * 4 ^ n + 16 ^ n))

/-- Step H2: the order-three recurrence from n >= 4 -/
def H2 : Prop :=
  (∀ n : ℕ, 4 ≤ n → a n = 42 * a (n - 1) - 336 * a (n - 2) + 512 * a (n - 3))

/-- Step H3: the generating function as a power series -/
def H3 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then 0 else a n) = G

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a167440.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a167440_R1
