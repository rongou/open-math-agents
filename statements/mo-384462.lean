import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parseval second-moment identity and convexity bounds for polynomial Dirichlet models

Source: https://mathoverflow.net/questions/384462 (second comment on the question).
In the function field / polynomial model where `ζ(s)` is modeled by a polynomial in `q^{-s}`,
`P(s) = ∑_{n=0}^{N-1} a_n q^{-ns}` (`q > 1`), the comment states that the second moment along
the vertical line `Re(s) = σ` equals `∑_{n=0}^{N-1} |a_n|^2 q^{-2 n σ}`, and compares it to
the `σ = 1/2` moment: for `σ ≥ 1/2` it is bounded above by the `σ = 1/2` moment, and for
`σ ≤ 1/2` it is bounded above by `q^{(N-1)(1 - 2σ)}` times the `σ = 1/2` moment.

Conventions:
* `q > 1` is real, `T = 2 π / log q` is the period in `t`, and
  `P(σ, t) = ∑ n : Fin N, a n * exp (-n * (σ + i t) * log q)` represents `∑ a_n q^{-n(σ + it)}`.
* The vertical second moment is the normalized period average `T⁻¹ * ∫ t in 0..T, ‖P σ t‖ ^ 2`.
* We prove the Parseval identity (1) and the upper bounds for `σ ≥ 1/2` (2) and `σ ≤ 1/2` (3).

Credit: @yhay81

Not stated here: the analytic behavior of the Riemann zeta function `ζ(s)` itself or the
question's query on deriving asymptotics with error terms for `ζ(σ + it)`.
-/

namespace OMA.S_mo_384462

/-- The Dirichlet polynomial `∑_{n < N} a_n q^{-n(σ + it)}` written via `Complex.exp`. -/
noncomputable def dirichletPoly (q : ℝ) (N : ℕ) (a : Fin N → ℂ) (σ t : ℝ) : ℂ :=
  ∑ n : Fin N, a n * Complex.exp (-(n.val : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) * (Real.log q : ℂ))

theorem main :
    ∀ (q : ℝ), 1 < q → ∀ (N : ℕ) (a : Fin N → ℂ) (σ : ℝ),
      let T : ℝ := 2 * Real.pi / Real.log q
      (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖dirichletPoly q N a σ t‖ ^ 2 =
        ∑ n : Fin N, ‖a n‖ ^ 2 * q ^ (-(2 * (n.val : ℝ)) * σ)) ∧
      ((1 : ℝ) / 2 ≤ σ →
        ∑ n : Fin N, ‖a n‖ ^ 2 * q ^ (-(2 * (n.val : ℝ)) * σ) ≤
        ∑ n : Fin N, ‖a n‖ ^ 2 * q ^ (-(n.val : ℝ))) ∧
      (σ ≤ (1 : ℝ) / 2 → 1 ≤ N →
        ∑ n : Fin N, ‖a n‖ ^ 2 * q ^ (-(2 * (n.val : ℝ)) * σ) ≤
        q ^ (((N - 1 : ℕ) : ℝ) * (1 - 2 * σ)) *
          ∑ n : Fin N, ‖a n‖ ^ 2 * q ^ (-(n.val : ℝ))) := by
  sorry

end OMA.S_mo_384462
