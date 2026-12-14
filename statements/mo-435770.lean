import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Fundamental group of the complement of an open `n`-ball in `ℝ^n` (`n ≥ 3`) need not be trivial

Source: https://mathoverflow.net/questions/435770

Credit: @yhay81

The question asks whether, for every `n ≥ 3` and every open subset `D ⊂ ℝ^n` homeomorphic
to the open unit `n`-ball `B^n = {x ∈ ℝ^n | ‖x‖ < 1}` whose complement `ℝ^n \ D` is
path-connected, the fundamental group `π_1(ℝ^n \ D)` must be trivial.

As noted in the comment, the answer is no: for `n = 3`, the open solid cylinder
`D = {(x, y, z) ∈ ℝ^3 | x² + y² < 1} = D^2 × ℝ` is open in `ℝ^3`, homeomorphic to `B^3`
via `(x, y, z) ↦ (x, y, √(1 - x² - y²) · z / √(1 + z²))`, has path-connected complement
`ℝ^3 \ D = (ℝ^2 \ D^2) × ℝ`, and retracts onto the unit circle `S^1 × {0} ⊂ ℝ^3 \ D`,
so `π_1(ℝ^3 \ D)` is nontrivial (isomorphic to `ℤ`).
-/

namespace OMA.S_mo_435770

theorem main :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ (D : Set (EuclideanSpace ℝ (Fin n))),
        IsOpen D →
        Nonempty (D ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
        IsPathConnected Dᶜ →
        ∀ x₀ : (Dᶜ : Set (EuclideanSpace ℝ (Fin n))),
          Subsingleton (FundamentalGroup (Dᶜ : Set (EuclideanSpace ℝ (Fin n))) x₀) := by
  sorry

end OMA.S_mo_435770
