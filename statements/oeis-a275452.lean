import Mathlib

/-!
# OEIS A275452: G.f. 3F2([1/9, 4/9, 7/9], [1/3, 1], 729 x)

Source: https://oeis.org/A275452
Credit: @ColeBallard

A275452(n), offset 0, is the coefficient of `x^n` in the hypergeometric series
`3F2([1/9, 4/9, 7/9], [1/3, 1], 729 x)`, i.e.
`a(n) = 729^n (1/9)_n (4/9)_n (7/9)_n / ((1/3)_n n!^2)` with `(c)_n` the rising factorial.
The entry lists this series among the other hypergeometric blind spots for Christol's conjecture
(Bostan link): it is a globally bounded D-finite series (integer coefficients, first-order
recurrence `n^2 (3n - 2) a(n) = 3 (9n - 8)(9n - 5)(9n - 2) a(n-1)`), and Christol's conjecture
predicts that every such series is the diagonal of a rational function. For this series the
prediction is a theorem: Abdelaziz-Koutschan-Maillard (J. Phys. A 53 (2020) 205201, arXiv:1912.10259)
show `3F2([1/9, 4/9, 7/9], [1/3, 1], 27 x) = Diag((1 - x - y)^(2/3) / (1 - x - y - z))` and, via
Denef-Lipshitz, that it is the diagonal of a rational function; Bostan-Yurkevich (arXiv:2008.12809)
give an elementary proof. Rescaling one variable turns `27 x` into `729 x`. We state the claim:
there are `d` and polynomials `P, Q` in `d` variables over `ℚ`, with `Q(0) ≠ 0`,
such that `a(n)` is the coefficient of `(x_1 ... x_d)^n` in the expansion of `P/Q`.

Conventions: `a` is `ℚ`-valued, defined by the Pochhammer product (`ascPochhammer ℚ n` evaluated
at the parameter); the rational function is `P * Q⁻¹` in `MvPowerSeries (Fin d) ℚ` (the inverse
exists since the constant coefficient of `Q` is nonzero); the monomial `(x_1 ... x_d)^n` is the
exponent vector `Finsupp.equivFunOnFinite.symm fun _ => n`.
The definition was checked against all 301 terms of the OEIS b-file (n = 0..300).
-/

namespace OMA.S_oeis_a275452

/-- A275452(n) = `729^n (1/9)_n (4/9)_n (7/9)_n / ((1/3)_n n!^2)`, the `n`-th coefficient of
`3F2([1/9, 4/9, 7/9], [1/3, 1], 729 x)`. -/
noncomputable def a (n : ℕ) : ℚ :=
  729 ^ n * (ascPochhammer ℚ n).eval (1 / 9 : ℚ) * (ascPochhammer ℚ n).eval (4 / 9 : ℚ) *
    (ascPochhammer ℚ n).eval (7 / 9 : ℚ) /
    ((ascPochhammer ℚ n).eval (1 / 3 : ℚ) * (n.factorial : ℚ) ^ 2)

/-- Christol's conjecture for A275452 (proved by Abdelaziz-Koutschan-Maillard 2020): its g.f. is
the diagonal of a rational function with rational coefficients. -/
theorem main :
    ∃ (d : ℕ) (P Q : MvPolynomial (Fin d) ℚ), MvPolynomial.constantCoeff Q ≠ 0 ∧
      ∀ n : ℕ, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n)
        ((P : MvPowerSeries (Fin d) ℚ) * (Q : MvPowerSeries (Fin d) ℚ)⁻¹) = a n := by
  sorry

end OMA.S_oeis_a275452
