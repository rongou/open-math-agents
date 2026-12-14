import OMAStatements.S_oeis_a122047

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a122047.R1: Mathar's recurrence and generating function for the Somos degree sequence

A122047 is the degree of the polynomial defined by a Somos-6 type recurrence.  R. J. Mathar's two
conjectures of Jul 15 2008 are the two conjuncts of `main`:

* `H1`: `a(n) = 3a(n-1) - 3a(n-2) + a(n-3) + a(n-5) - 3a(n-6) + 3a(n-7) - a(n-8)` for `n >= 8`.
* `H2`: the generating function, stated as
  `(Sum a(n) x^n) * (1 + x + x^2 + x^3 + x^4) * (1 - x)^4 = x^2` over `Q`.

`H1` is the order-eight recurrence, stated from the first `n` at which all its terms exist; `H2` is
the closed rational generating function with the denominator cleared.  The two are independent: the
denominator has the cyclotomic factor `1 + x + ... + x^4` that the recurrence alone does not force.
-/

namespace OMA.R_oeis_a122047_R1

open PowerSeries

open OMA.S_oeis_a122047

/-- Step H1: the order-eight recurrence from n >= 8 -/
def H1 : Prop :=
  (∀ n : ℕ, 8 ≤ n → a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + a (n - 5) - 3 * a (n - 6) + 3 * a (n - 7) - a (n - 8))

/-- Step H2: the generating function x^2 / ((1+x+x^2+x^3+x^4)(1-x)^4) -/
def H2 : Prop :=
  (PowerSeries.mk (fun n => (a n : ℚ)) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) * (1 - X) ^ 4 = X ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a122047.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a122047_R1
