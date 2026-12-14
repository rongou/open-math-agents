import Mathlib

/-!
# A333586: the twin-prime Skewes number and its Hardy-Littlewood prediction

Source: https://oeis.org/A333586 , https://arxiv.org/abs/1107.2809
Credit: @markbentzjr

The OEIS page defines `a(n)` as the least prime `p1` starting an admissible consecutive-prime
`n`-tuple of minimal span, with first gap `p2 - p1 = 2`, at which the difference between the
occurrence count and the prediction of the first Hardy-Littlewood conjecture first changes sign.
For `n = 2` there is only one tuple shape, `(p, p + 2)`, so there is no lexicographic choice to
encode. The first term is `a(2) = 1369391`.

Conventions:
- This file formalizes the twin-prime case `n = 2`. The later entries require separate
  Hardy-Littlewood constants for several longer tuple shapes and are not part of this statement.
- `twinPrimeCount x` counts twin-prime pairs by their smaller member `p`, for `p ≤ x`. This is
  the `p <= P` convention used in the OEIS example. Between two such starting primes the count is
  constant while the integral increases, so the first upward sign change can be detected by looking
  only at twin-prime starting primes.
- `li2 x` is exactly `∫_{2}^{x} dt / (log t)^2`, the integral written explicitly in the OEIS
  example. It is not the version missing the `2 / log 2` integration constant.
- `twinPrimeConstant` is `2 * ∏_{p>2} (1 - 1 / (p - 1)^2)`. In the infinite product the factor at
  `p = 2` is defined to be `1`, so the product is literally over all terms of `Nat.Primes` while
  only odd primes contribute nontrivially.
- Following the PARI programs linked from the OEIS page, the crossing event is nonnegative
  (`0 ≤`) rather than strictly positive. At the stated twin prime it is numerically positive, so
  the distinction does not affect this term.
- The asymptotic limit is taken along natural numbers. This is the usual integer-counting form;
  the count is constant on each unit interval, so it is equivalent to the real-`x` formulation.
- The first conjunct of the theorem is the twin-prime case of the first Hardy-Littlewood
  asymptotic prediction used in the OEIS definition. The second conjunct is the sharp first-term
  assertion `a(2) = 1369391`.
-/

namespace OMA.S_oeis_a333586

/-- The Hardy-Littlewood twin-prime constant
`2 * ∏_{p>2} (1 - 1 / (p - 1)^2)`. -/
noncomputable def twinPrimeConstant : ℝ :=
  2 * ∏' p : Nat.Primes,
    if (p : ℕ) = 2 then (1 : ℝ)
    else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2

/-- The integral `∫_{2}^{x} dt / (log t)^2`. -/
noncomputable def li2 (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / ((Real.log t) ^ 2)

/-- The number of twin-prime pairs `(p, p + 2)` with smaller member at most `x`. -/
def twinPrimeCount (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter fun p => p.Prime ∧ (p + 2).Prime).card

/-- The counted twin primes minus their Hardy-Littlewood prediction at `x`. -/
noncomputable def twinPrimeDifference (x : ℕ) : ℝ :=
  (twinPrimeCount x : ℝ) - twinPrimeConstant * li2 (x : ℝ)

/-- `p` is the first twin-prime starting prime at which the count minus the Hardy-Littlewood
prediction becomes nonnegative, with all earlier twin-prime starting primes strictly negative. -/
noncomputable def IsFirstTwinSkewesNumber (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ 0 ≤ twinPrimeDifference p ∧
    ∀ q : ℕ, q.Prime → (q + 2).Prime → q < p → twinPrimeDifference q < 0

/-- The Hardy-Littlewood asymptotic for twin primes, together with the first Skewes sign change
recorded as the `n = 2` term of A333586. -/
theorem main :
    Filter.Tendsto
      (fun x : ℕ => (twinPrimeCount x : ℝ) / (twinPrimeConstant * li2 (x : ℝ)))
      Filter.atTop (nhds (1 : ℝ)) ∧
    IsFirstTwinSkewesNumber 1369391 := by
  sorry

end OMA.S_oeis_a333586
