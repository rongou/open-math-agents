import Mathlib

namespace OMA.S_mo_40623

/-- Riccati descent transformation (Bernoulli/Euler):
If `w` solves the transformed Riccati ODE
`w'(t) + (b / (α + 3)) * w(t)^2 = (a / (α + 3)) * t^(-(α + 4) / (α + 3))`
on `(0, ∞)` with `w(x^(α + 3)) ≠ 0`, then `y(x) = 1 / (a * x) + 1 / (x^2 * w(x^(α + 3)))`
solves `y'(x) + a * y(x)^2 = b * x^α` on `(0, ∞)`.
Moreover, the exponent map `α ↦ -(α + 4) / (α + 3)` sends `-4n / (2n - 1)` to
`-4(n - 1) / (2(n - 1) - 1)` for every integer `n`. -/
theorem main :
    (∀ (a b α : ℝ) (w : ℝ → ℝ),
      a ≠ 0 → α ≠ -3 →
      (∀ t : ℝ, 0 < t →
        HasDerivAt w
          ((a / (α + 3)) * t ^ (-(α + 4) / (α + 3)) - (b / (α + 3)) * (w t) ^ 2) t) →
      (∀ x : ℝ, 0 < x → w (x ^ (α + 3)) ≠ 0) →
      ∀ x : ℝ, 0 < x →
        HasDerivAt (fun x => 1 / (a * x) + 1 / (x ^ 2 * w (x ^ (α + 3))))
          (b * x ^ α - a * (1 / (a * x) + 1 / (x ^ 2 * w (x ^ (α + 3)))) ^ 2) x) ∧
    (∀ n : ℤ,
      let α : ℝ := -(4 * (n : ℝ)) / (2 * (n : ℝ) - 1)
      α ≠ -3 ∧ -(α + 4) / (α + 3) = -(4 * ((n - 1 : ℤ) : ℝ)) / (2 * ((n - 1 : ℤ) : ℝ) - 1)) := by
  sorry

end OMA.S_mo_40623
