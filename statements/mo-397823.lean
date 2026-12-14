import Mathlib

/-!
# Entropy-regularised optimisation over a discrete distribution with prescribed mean
Source: https://mathoverflow.net/questions/397823

The asker wants to solve
`max_{q ≥ 0} ∑_{n=-N}^{N} (e_n - log q_n) q_n` subject to `∑ q_n = 1` and `∑ n q_n / N = x`,
for given reals `e_n` and `-1 < x < 1`.  Indices `n = -N, ..., N` are encoded by `i : Fin (2N+1)`
with `n = i - N`; `Real.log 0 = 0` matches the convention `0 log 0 = 0`.

Claim (for `N ≥ 1`): the problem has a unique maximiser `q`, it is strictly positive and of the
Gibbs form `q_n = exp(e_n + a + b n / N)` for two real multipliers `a, b`; the system
`∑ q_n = 1`, `∑ n q_n / N = x` for `(a, b)` is thus solvable, and its solution is the optimum
(the stationarity system is both necessary and sufficient).  This reduces the problem to a smooth
two-parameter convex problem.
-/

namespace OMA.S_mo_397823

/-- Objective `∑ (e_n - log q_n) q_n`. -/
noncomputable def obj {N : ℕ} (e q : Fin (2 * N + 1) → ℝ) : ℝ :=
  ∑ i, (e i - Real.log (q i)) * q i

/-- Feasibility: nonnegative, total mass `1`, mean of `n / N` equal to `x`, where `n = i - N`. -/
def Feasible {N : ℕ} (x : ℝ) (q : Fin (2 * N + 1) → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∑ i : Fin (2 * N + 1), (((i : ℕ) : ℝ) - N) / N * q i = x

theorem main : ∀ (N : ℕ), 0 < N → ∀ (e : Fin (2 * N + 1) → ℝ) (x : ℝ), -1 < x → x < 1 →
    ∃ q : Fin (2 * N + 1) → ℝ, Feasible x q ∧
      (∀ q' : Fin (2 * N + 1) → ℝ, Feasible x q' →
        obj e q' ≤ obj e q ∧ (obj e q' = obj e q → q' = q)) ∧
      ∃ a b : ℝ, ∀ i, q i = Real.exp (e i + a + b * ((((i : ℕ) : ℝ) - N) / N)) := by
  sorry

end OMA.S_mo_397823
