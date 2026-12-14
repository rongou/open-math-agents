import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Looking for a counterexample for Ruelle's inequality on compact manifold

Source: https://mathoverflow.net/questions/328103
Credit: @yhay81

The question studies Lyapunov exponents and Ruelle's inequality for dynamical
systems. A foundational ingredient in the existence of maximal Lyapunov
exponents (via Fekete's subadditive lemma) is the subadditivity of
`n ↦ Real.log ‖A ^ n‖` in a normed ring. We formalize this subadditivity
and the linear upper bound: for any element `A` of a normed ring such that
`A ^ n ≠ 0` for all `n ≥ 1`, the sequence `f n = Real.log ‖A ^ n‖` satisfies
1. `f (m + n) ≤ f m + f n` for all `m ≥ 1`, `n ≥ 1`, and
2. `f n ≤ n * f 1` for all `n ≥ 1`.
-/

namespace OMA.S_mo_328103

theorem main :
    ∀ (A : Type) [NormedRing A] (a : A),
      (∀ n : ℕ, 1 ≤ n → a ^ n ≠ 0) →
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        Real.log ‖a ^ (m + n)‖ ≤ Real.log ‖a ^ m‖ + Real.log ‖a ^ n‖) ∧
      (∀ n : ℕ, 1 ≤ n → Real.log ‖a ^ n‖ ≤ (n : ℝ) * Real.log ‖a‖) := by
  sorry

end OMA.S_mo_328103
