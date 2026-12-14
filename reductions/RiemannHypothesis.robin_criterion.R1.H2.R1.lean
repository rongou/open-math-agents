import OMAReductions.R_RiemannHypothesis_robin_criterion_R1

-- Reduction RiemannHypothesis.robin_criterion.R1.H2.R1 of Robin's criterion, converse direction
-- Credit: @ASamSam
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The converse of Robin's criterion, with the prime number theorem split off

The converse (Robin's inequality for every `n > 5040` implies the Riemann Hypothesis) is proved in
Robin1984 (Jonas Whidden, https://github.com/kimihiro64/Robin1984, Apache-2.0) along Robin's 1984
argument: if some zero of `ζ` has real part `b > 1/2`, Nicolas's oscillation theorem gives
infinitely many colossally abundant `n` with `σ(n)/n ≥ e^γ log log n`.  That argument rests, through
Mertens' third theorem with the Rosser-Schoenfeld error term, on the prime number theorem with the
error `O(x / log² x)` for Chebyshev's `θ`; this is the single largest piece of its dependency cone
(the PrimeNumberTheoremAnd project's proof).

The two pieces fit a submission each:

* `H1` is the prime number theorem with that error term, for `θ(x) = ∑_{p ≤ x} log p`.
* `H2` is the rest of the converse, assuming `H1`.

The assembly is `H2 H1`.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1

open Real
open scoped ArithmeticFunction.sigma

/-- The prime number theorem with error term: `|θ(x) - x| ≤ C x / log² x` for `x ≥ 2`, where
`θ(x) = ∑_{p ≤ x prime} log p` is Chebyshev's function. -/
def H1 : Prop :=
  ∃ C ≥ 0, ∀ x ≥ (2 : ℝ), |Chebyshev.theta x - x| ≤ C * x / log x ^ 2

/-- The converse of Robin's criterion, given the prime number theorem with error term. -/
def H2 : Prop :=
  (∃ C ≥ 0, ∀ x ≥ (2 : ℝ), |Chebyshev.theta x - x| ≤ C * x / log x ^ 2) →
    (∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n)) →
      RiemannHypothesis

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_R1.H2 := by
  intro h1 h2
  exact h2 h1

end OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1
