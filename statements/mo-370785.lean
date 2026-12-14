import Mathlib

/-! # Numerical algorithms for geodesically convex optimization
Source: https://mathoverflow.net/questions/370785

Dense search with a running best is a derivative-free algorithm. The theorem
is stated for arbitrary continuous real-valued functions on a space with a
dense enumeration, so it applies in particular to finite-valued geodesically
convex functions on finite-dimensional Hadamard manifolds. No minimizer or
lower bound is assumed. The conclusion says that every strict threshold above
the infimum is eventually beaten (also when the infimum is minus infinity).
There is no asserted stopping certificate or convergence rate.
-/
namespace OMA.S_mo_370785

/-- Index returned after evaluating entries zero through n. -/
noncomputable def bestIndex {X : Type*} (f : X → ℝ) (a : ℕ → X) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if f (a (n + 1)) < f (a (bestIndex f a n)) then n + 1 else bestIndex f a n

theorem main : ∀ (X : Type*) [TopologicalSpace X] (f : X → ℝ) (a : ℕ → X),
    Continuous f → DenseRange a →
    (∀ n, bestIndex f a n ≤ n) ∧
    (∀ n k, k ≤ n → f (a (bestIndex f a n)) ≤ f (a k)) ∧
    (∀ t : ℝ, (∃ x, f x < t) →
      ∃ N : ℕ, ∀ n ≥ N, f (a (bestIndex f a n)) < t) := by
  sorry

end OMA.S_mo_370785
