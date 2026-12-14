import Mathlib

/-!
# The power-divergence generating functions `φ_m`

Source: arXiv:2204.01306, Remark (a). For `m ∈ (0, ∞) \ {1}` let
`φ_m(r) = (r^m - 1 - m(r - 1)) / (m(m - 1))` on `r ≥ 0`. The remark notes that `φ_m` is
strictly convex with `φ_m(1) = φ_m'(1) = 0` and `φ_m''(1) = 1`, so `φ_m(r) > 0` for `r ≠ 1`,
and that `φ_m(r) → r ln r - (r - 1)` as `m → 1`.

Stated here: for every such `m`, `φ_m` is strictly convex on `[0, ∞)`, `φ_m(1) = 0`, and
`φ_m(r) > 0` for `r ≥ 0`, `r ≠ 1`; and for each fixed `r > 0`, `φ_m(r) → r ln r - (r - 1)` as
`m → 1` (`m ≠ 1`). The derivative values at `1` are not stated.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2204_01306

theorem main :
    (∀ m : ℝ, 0 < m → m ≠ 1 →
      StrictConvexOn ℝ (Set.Ici 0) (fun r : ℝ => (r ^ m - 1 - m * (r - 1)) / (m * (m - 1))) ∧
      ((1 : ℝ) ^ m - 1 - m * (1 - 1)) / (m * (m - 1)) = 0 ∧
      ∀ r : ℝ, 0 ≤ r → r ≠ 1 → 0 < (r ^ m - 1 - m * (r - 1)) / (m * (m - 1))) ∧
    ∀ r : ℝ, 0 < r →
      Filter.Tendsto (fun m : ℝ => (r ^ m - 1 - m * (r - 1)) / (m * (m - 1)))
        (nhdsWithin 1 {1}ᶜ) (nhds (r * Real.log r - (r - 1))) := by
  sorry

end OMA.S_arxiv_2204_01306
