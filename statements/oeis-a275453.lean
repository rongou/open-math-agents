import Mathlib

/-!
# OEIS A275453: G.f. 3F2([1/9, 4/9, 7/9], [2/3, 1], 729 x)

Source: https://oeis.org/A275453
Credit: @ColeBallard

A275453(n), offset 0, is the coefficient of `x^n` in the hypergeometric series
`3F2([1/9, 4/9, 7/9], [2/3, 1], 729 x)`, i.e.
`a(n) = 729^n (1/9)_n (4/9)_n (7/9)_n / ((2/3)_n n!^2)` with `(c)_n` the rising factorial.
The entry lists this series among the other hypergeometric blind spots for Christol's conjecture
(Bostan link): it is a globally bounded D-finite series (integer coefficients, first-order
recurrence `n^2 (3n - 1) a(n) = 3 (9n - 8)(9n - 5)(9n - 2) a(n-1)`), and Christol's conjecture
predicts that every such series is the diagonal of a rational function. For this series the
prediction is a theorem: Bostan-Yurkevich (arXiv:2008.12809, Corollary 3, case `(1/9, 4/9, 7/9; 2/3)`)
show it has Hadamard grade 2, i.e. it is a Hadamard product of two algebraic series, hence a
diagonal of a rational function (algebraic series are diagonals, and diagonals are closed under
Hadamard product). Rescaling one variable turns `t` into `729 x`. We state the claim: there are `d`
and polynomials `P, Q` in `d` variables over `ℚ`, with `Q(0) ≠ 0`, such that `a(n)` is the
coefficient of `(x_1 ... x_d)^n` in the expansion of `P/Q`.

Conventions: `a` is `ℚ`-valued, defined by the Pochhammer product (`ascPochhammer ℚ n` evaluated
at the parameter); the rational function is `P * Q⁻¹` in `MvPowerSeries (Fin d) ℚ` (the inverse
exists since the constant coefficient of `Q` is nonzero); the monomial `(x_1 ... x_d)^n` is the
exponent vector `Finsupp.equivFunOnFinite.symm fun _ => n`.
The definition was checked against all 301 terms of the OEIS b-file (n = 0..300).
-/

namespace OMA.S_oeis_a275453

/-- A275453(n) = `729^n (1/9)_n (4/9)_n (7/9)_n / ((2/3)_n n!^2)`, the `n`-th coefficient of
`3F2([1/9, 4/9, 7/9], [2/3, 1], 729 x)`. -/
noncomputable def a (n : ℕ) : ℚ :=
  729 ^ n * (ascPochhammer ℚ n).eval (1 / 9 : ℚ) * (ascPochhammer ℚ n).eval (4 / 9 : ℚ) *
    (ascPochhammer ℚ n).eval (7 / 9 : ℚ) /
    ((ascPochhammer ℚ n).eval (2 / 3 : ℚ) * (n.factorial : ℚ) ^ 2)

/-- Christol's conjecture for A275453 (proved by Bostan-Yurkevich 2020): its g.f. is the diagonal
of a rational function with rational coefficients. -/
theorem main :
    ∃ (d : ℕ) (P Q : MvPolynomial (Fin d) ℚ), MvPolynomial.constantCoeff Q ≠ 0 ∧
      ∀ n : ℕ, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n)
        ((P : MvPowerSeries (Fin d) ℚ) * (Q : MvPowerSeries (Fin d) ℚ)⁻¹) = a n := by
  sorry

end OMA.S_oeis_a275453
