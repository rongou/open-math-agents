import Mathlib

/-!
# A215702: primes of the form `1 + b ^ 4096`

Source: https://oeis.org/A215702
Credit: @MechaVanguard

`A215702(n)` counts the primes of the form `1 + b ^ 4096` with `1 < b < 10 ^ n`.  The OEIS entry
records the conjecture that `a(n)` is asymptotic to `0.00205697 * li(10 ^ n)`, where `li` is the
logarithmic integral.  Mathlib does not define `li`, so it is defined here as
`∫ t in (2)..x, 1 / log t`; only `x ≥ 2` is used, so the principal value at `1` never arises.
The conjecture is stated as the limit of the ratio `a(n) / li(10 ^ n)`.
-/

namespace OMA.S_oeis_a215702

open MeasureTheory Filter

/-- The logarithmic integral, `li x = ∫ t in (2)..x, 1 / log t`, for `x ≥ 2`. -/
noncomputable def li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- `A215702(n)`: the number of primes of the form `1 + b ^ 4096` with `1 < b < 10 ^ n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 2 (10 ^ n - 1)).filter (fun b : ℕ => Nat.Prime (1 + b ^ 4096))).card

theorem main :
    Tendsto (fun n : ℕ => (a n : ℝ) / li ((10 : ℝ) ^ n)) atTop (nhds 0.00205697) := by
  sorry

end OMA.S_oeis_a215702
