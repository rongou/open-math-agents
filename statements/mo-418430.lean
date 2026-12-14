import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hardy space H²(𝔻) radial Parseval identity and monotonicity for analytic polynomials

Source: https://mathoverflow.net/questions/418430 (question body).

The question recalls the definition of the Hardy space `H_p` on the open unit disk via the radial
norm `sup_{0 < r < 1} ‖f(r ·)‖_{L_p(𝕋)}` and its identification with boundary functions whose
Fourier series have only nonnegative frequencies `∑_{n ≥ 0} c_n e^{i n θ}`. Here we formalize the
exact `H²` radial Parseval identity and monotonicity for any analytic polynomial
`f(z) = ∑ n ∈ Finset.range N, c n * z ^ n`:
1. For every `r : ℝ`,
   `(1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 = ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n)`.
2. For `0 ≤ r₁ ≤ r₂`, the radial `L²` mean at `r₁` is at most that at `r₂`, and for `0 ≤ r ≤ 1`,
   it is bounded above by `∑ n ∈ Finset.range N, ‖c n‖ ^ 2`.

Credit: @yhay81

Not stated here: general analytic functions on the unit disk, `H_p` for `p ≠ 2`, complementation
of `H_p` in `L_p(𝕋)` for `1 < p < ∞`, and Hardy-Orlicz spaces `H_φ`.
-/

namespace OMA.S_mo_418430

/-- Analytic polynomial `∑_{n < N} c_n z^n`. -/
noncomputable def polyEval (N : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, c n * z ^ n

/-- For any analytic polynomial `f(z) = ∑_{n < N} c_n z^n`, its radial `L²` mean on the circle
of radius `r` equals `∑_{n < N} ‖c_n‖² r^(2n)`, is monotone increasing for `0 ≤ r₁ ≤ r₂`, and is
bounded by `∑_{n < N} ‖c_n‖²` for `0 ≤ r ≤ 1`. -/
theorem main :
    ∀ (N : ℕ) (c : ℕ → ℂ),
      (∀ r : ℝ,
        (1 / (2 * Real.pi)) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖polyEval N c ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) =
          ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n)) ∧
      (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ →
        (1 / (2 * Real.pi)) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖polyEval N c ((r₁ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) ≤
        (1 / (2 * Real.pi)) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖polyEval N c ((r₂ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)) ∧
      (∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        (1 / (2 * Real.pi)) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖polyEval N c ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) ≤
          ∑ n ∈ Finset.range N, ‖c n‖ ^ 2) := by
  sorry

end OMA.S_mo_418430
