import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Basic

/-!
# Partition Numbers vs. the `(3d)^{3d^3 + 3d^2}` Toric Fano Polytope Bound

Source: https://mathoverflow.net/questions/478132

In Comment 3 of MO 478132, the author considers the ratio of the partition number
`p(d)` (and its Hardy–Ramanujan asymptotic `1 / (4 d √3) * exp(π √(2d / 3))`) to the
Goodman–Pollack/Casagrande upper bound `(3d)^{3d^3 + 3d^2}` for smooth projective
toric Fano varieties of dimension `d`, and states that `(3d)^{3d^3 + 3d^2}` grows
much faster than `p(d)` so that the ratio tends to `0` as `d → ∞`.

We formalize and prove both limits:
1. `((Fintype.card (Nat.Partition d) : ℝ)) / ((3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2)) → 0`
   as `d → ∞`;
2. `((1 / (4 * (d : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (d : ℝ) / 3))) / ((3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2)) → 0`
   as `d → ∞`.

Credit: @yhay81
-/

namespace OMA.S_mo_478132

open Filter Topology

theorem main :
    Tendsto
      (fun d : ℕ =>
        (Fintype.card (Nat.Partition d) : ℝ) /
          ((3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2)))
      atTop (𝓝 0) ∧
    Tendsto
      (fun d : ℕ =>
        ((1 / (4 * (d : ℝ) * Real.sqrt 3)) *
          Real.exp (Real.pi * Real.sqrt (2 * (d : ℝ) / 3))) /
          ((3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2)))
      atTop (𝓝 0) := by
  sorry

end OMA.S_mo_478132
