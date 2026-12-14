import Mathlib

/-!
# Convex potentials do not preserve log-concavity of the initial law under gradient flow
Source: https://mathoverflow.net/questions/377724

The asker starts from a log-concave law `mu0` on `R^d` (density `exp(-U)` with `Hess U >= c I`, `c > 0`),
runs the gradient flow `x' = -grad f(x)` of a `C^2` function `f`, and asks under which conditions
on `f` the pushed-forward law `mu_t` is again log-concave.

The natural first guess is that convexity of `f` suffices. We show that it does not, already for
`mu0` the standard Gaussian (`U = x^2/2`, `U'' = 1`) and the smooth convex `f(x) = x^4 / 4`:
for every family of flow maps `X t x` solving the gradient-flow ODE for `t >= 0`
(`X 0 x = x`), the law `mu_{1/2} = (X 1/2)_# mu0` is NOT log-concave.
Log-concavity of a measure `nu` is the standard (Borell) one:
`nu (l A + (1-l) B) >= nu(A)^l nu(B)^(1-l)` for all `0 < l < 1` and Borel sets `A`, `B`.
-/

namespace OMA.S_mo_377724

open scoped Pointwise

/-- Borell's notion of a log-concave measure on the real line. -/
def IsLogConcave (ν : MeasureTheory.Measure ℝ) : Prop :=
  ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B → ∀ l : ℝ, 0 < l → l < 1 →
    ν A ^ l * ν B ^ (1 - l) ≤ ν (l • A + (1 - l) • B)

/-- The convex `C^2` (indeed smooth) potential `f(x) = x^4 / 4`. -/
noncomputable def f (x : ℝ) : ℝ := x ^ 4 / 4

theorem main :
    ∀ X : ℝ → ℝ → ℝ,
      (∀ x, X 0 x = x) →
      (∀ x, ∀ t : ℝ, 0 < t → HasDerivAt (fun s => X s x) (-deriv f (X t x)) t) →
      (∀ x, HasDerivWithinAt (fun s => X s x) (-deriv f x) (Set.Ici 0) 0) →
      ¬ IsLogConcave
        (MeasureTheory.Measure.map (X (1 / 2)) (ProbabilityTheory.gaussianReal 0 1)) := by
  sorry

end OMA.S_mo_377724
