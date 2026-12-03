import Mathlib

namespace OMA.S_mo_369262

/-- With `f(x)=2x²`, deterministic zero noise and step size one, the
    recursion from the question has `x₀=1`, `xₙ=(-3)ⁿ`, and minimizer zero.
    Its distance from the minimizer eventually exceeds every constant times
    `sqrt(n+1)`, so the requested square-root bound is not universal.
    Source: https://mathoverflow.net/questions/369262
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    let f : ℝ → ℝ := fun x => 2*x^2
    let x : ℕ → ℝ := fun n => (-3)^n
    (∀ y, f 0 ≤ f y) ∧ x 0 = 1 ∧
    (∀ n, x (n+1) = x n - deriv f (x n)) ∧
    (∀ C : ℝ, 0 < C → ∃ n : ℕ, C * Real.sqrt (n+1) < |x n|) := by
  sorry

end OMA.S_mo_369262