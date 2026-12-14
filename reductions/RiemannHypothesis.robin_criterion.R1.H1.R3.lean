import OMAReductions.R_RiemannHypothesis_robin_criterion_R1

-- Reduction RiemannHypothesis.robin_criterion.R1.H1.R3 of Robin's criterion, forward direction
-- Credit: @ASamSam
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The forward direction of Robin's criterion, split at `log n = 74500`

This follows Jonas Whidden's Lean proof of Robin's criterion, Robin1984
(https://github.com/kimihiro64/Robin1984, Apache-2.0).

* `H1` is the finite range `5040 < n`, `log n < 74500`. It holds unconditionally: Robin1984 checks it by certificates
  (a startup range `n < 720720`, then 36 rows of `log n` intervals built on exact products over primes up to 10⁵).
* `H2` is Robin's 1984 theorem for large `n`: under the Riemann Hypothesis the inequality holds when `log n ≥ 74500`
  (Robin1984's `nativeRobinInequality_of_RH_large_log`).

Unlike the cut at `log n = exp 30` of `R1.H1.R1`, the finite range here needs no computation of zeros of `ζ`: the cut
is where Robin1984's finite certificates end.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R3

open Real
open scoped ArithmeticFunction.sigma

/-- Robin's inequality in the finite range `5040 < n`, `log n < 74500` (unconditional). -/
def H1 : Prop :=
  ∀ n : ℕ, 5040 < n → log n < 74500 →
    σ 1 n < (exp eulerMascheroniConstant) * n * log (log n)

/-- Robin's inequality for every `n` with `log n ≥ 74500`, under the Riemann Hypothesis. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ n : ℕ, 74500 ≤ log n →
    σ 1 n < (exp eulerMascheroniConstant) * n * log (log n)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_R1.H1 := by
  intro h1 h2 hRH n hn
  by_cases h : log (n : ℝ) < 74500
  · exact h1 n hn h
  · exact h2 hRH n (not_lt.mp h)

end OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R3
