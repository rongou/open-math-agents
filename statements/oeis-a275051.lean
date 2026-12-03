import Mathlib

/-!
# OEIS A275051: G.f. 3F2([1/9, 4/9, 5/9], [1/3, 1], 729 x)

Source: https://oeis.org/A275051
Credit: @ColeBallard

A275051(n), offset 0, is the coefficient of `x^n` in the hypergeometric series
`3F2([1/9, 4/9, 5/9], [1/3, 1], 729 x)`, i.e.
`a(n) = 729^n (1/9)_n (4/9)_n (5/9)_n / ((1/3)_n n!^2)` with `(c)_n` the rising factorial.
This is Christol's original example (1987) of a globally bounded D-finite series of intermediate
monodromy weight: its coefficients are integers and it satisfies the first-order recurrence
`n^2 (3n - 2) a(n) = 3 (9n - 8)(9n - 5)(9n - 4) a(n-1)`. Christol's conjecture predicts that every
globally bounded D-finite series is the diagonal of a rational function. For this series that is
still open: Abdelaziz-Koutschan-Maillard (J. Phys. A 53 (2020) 205201) give arguments that it is
"likely" a diagonal but do not prove it, and Bostan-Yurkevich (arXiv:2008.12809) list it as unsolved.
The entry quotes Boukraa et al., who note that a related conjecture on adjoint-homomorphic factors
could instead show that the series is *not* a diagonal. We state the claim predicted by Christol's
conjecture: there are `d` and polynomials `P, Q` in `d` variables over `ℚ`, with `Q(0) ≠ 0`,
such that `a(n)` is the coefficient of `(x_1 ... x_d)^n` in the expansion of `P/Q`.

Conventions: `a` is `ℚ`-valued, defined by the Pochhammer product (`ascPochhammer ℚ n` evaluated
at the parameter); the rational function is `P * Q⁻¹` in `MvPowerSeries (Fin d) ℚ` (the inverse
exists since the constant coefficient of `Q` is nonzero); the monomial `(x_1 ... x_d)^n` is the
exponent vector `Finsupp.equivFunOnFinite.symm fun _ => n`.
The definition was checked against all 201 terms of the OEIS b-file (n = 0..200).
-/

namespace OMA.S_oeis_a275051

/-- A275051(n) = `729^n (1/9)_n (4/9)_n (5/9)_n / ((1/3)_n n!^2)`, the `n`-th coefficient of
`3F2([1/9, 4/9, 5/9], [1/3, 1], 729 x)`. -/
noncomputable def a (n : ℕ) : ℚ :=
  729 ^ n * (ascPochhammer ℚ n).eval (1 / 9 : ℚ) * (ascPochhammer ℚ n).eval (4 / 9 : ℚ) *
    (ascPochhammer ℚ n).eval (5 / 9 : ℚ) /
    ((ascPochhammer ℚ n).eval (1 / 3 : ℚ) * (n.factorial : ℚ) ^ 2)

/-- The predicted claim of Christol's conjecture for A275051: its g.f. is the diagonal of a rational
function with rational coefficients. -/
theorem main :
    ∃ (d : ℕ) (P Q : MvPolynomial (Fin d) ℚ), MvPolynomial.constantCoeff Q ≠ 0 ∧
      ∀ n : ℕ, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n)
        ((P : MvPowerSeries (Fin d) ℚ) * (Q : MvPowerSeries (Fin d) ℚ)⁻¹) = a n := by
  sorry

end OMA.S_oeis_a275051
