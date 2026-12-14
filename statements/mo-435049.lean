import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dimension reduction and isoperimetric inequality

Source: https://mathoverflow.net/questions/435049
Credit: @yhay81

The question asks whether the `(n - 1)`-dimensional isoperimetric inequality
`vol_{n-1}(V) ≤ C · (vol_{n-2}(∂V))^{(n-1)/(n-2)}` can be retrieved from the `n`-dimensional
isoperimetric inequality `vol_n(U) ≤ c_n · (vol_{n-1}(∂U))^{n/(n-1)}` by dimensional reduction.

We formalize the optimal-cylinder dimensional reduction: for any integer `n ≥ 3`, constant
`c_n > 0`, and domain `V ⊂ ℝ^{n-1}` with volume `v > 0` and perimeter `p > 0`, applying the
`n`-dimensional isoperimetric inequality to cylinders `U_L = V × [0, L]` (which have volume
`L · v` and surface area `2 · v + L · p`) and optimizing over `L > 0` (at `L = 2(n - 1)v / p`)
yields the exact `(n - 1)`-dimensional isoperimetric exponent `(n - 1) / (n - 2)` with explicit
constant `(c_n · (2 n)^{n/(n-1)} / (2 (n - 1)))^{(n-1)/(n-2)}`.
-/

namespace OMA.S_mo_435049

theorem main :
    ∀ (n : ℕ) (c_n v p : ℝ),
      3 ≤ n → 0 < c_n → 0 < v → 0 < p →
      (∀ L : ℝ, 0 < L →
        L * v ≤ c_n * (2 * v + L * p) ^ ((n : ℝ) / ((n : ℝ) - 1))) →
      v ≤ (c_n * (2 * (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) - 1)) / (2 * ((n : ℝ) - 1))) ^
            (((n : ℝ) - 1) / ((n : ℝ) - 2)) *
          p ^ (((n : ℝ) - 1) / ((n : ℝ) - 2)) := by
  sorry

end OMA.S_mo_435049
