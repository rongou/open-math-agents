import Mathlib

/-! # Natural connection on U(1) principal bundles over S^2 with Chern number > 1
https://mathoverflow.net/questions/116074

Work upstairs on the cyclic cover. The effective circle coordinate of a scalar
rotation u is u^n. Lift its standard one-parameter subgroup and test reproduction
of its generator i by the proposed connection form. -/
namespace OMA.S_mo_116074
open Complex
noncomputable def rot (n : ℕ) (t : ℝ) : ℂ := exp (t * I / n)
noncomputable def hopf (z w v s : ℂ) : ℂ := star z * v + star w * s

theorem main : ∀ n : ℕ, 1 < n →
    (∀ t : ℝ, rot n t ^ n = exp (t * I)) ∧
    ∀ z w : ℂ, normSq z + normSq w = 1 → ∀ c : ℝ,
      ((c : ℂ) * hopf z w (deriv (fun t => rot n t * z) 0)
        (deriv (fun t => rot n t * w) 0) = I ↔ c = n) := by sorry
end OMA.S_mo_116074
