import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic

/-!
# Discrete 2D Minkowski balance condition for closed polygons

Source: https://mathoverflow.net/questions/320652 (question body and comments).

In stating Minkowski's problem, the question notes the necessary balance condition
`∫_{S^{d-1}} ω dS(ω) = 0`, which in the discrete polytope case (noted in the comments) asserts
that the sum of facet area-weighted outward normal vectors vanishes. We state the 2D polygonal
case: for any closed polygon with vertices `v : Fin (m + 1) → ℝ × ℝ`, defining the edge vector
`e i = (v (i + 1)).1 - (v i).1, (v (i + 1)).2 - (v i).2` and the area-weighted normal vector
`n i = ((v (i + 1)).2 - (v i).2, -((v (i + 1)).1 - (v i).1))`, each `n i` is orthogonal to
`e i`, has the same squared Euclidean length as `e i`, and the sum of the weighted normal
vectors vanishes: `∑ i : Fin (m + 1), (n i).1 = 0` and `∑ i : Fin (m + 1), (n i).2 = 0`.

Credit: @yhay81

Not stated here: Pogorelov's or Alexandrov's existence theorem for the Minkowski problem, or
closed-form volume formulas in terms of the Gauss curvature function `f`.
-/

namespace OMA.S_mo_320652

theorem main :
    ∀ (m : ℕ) (v : Fin (m + 1) → ℝ × ℝ),
      let e : Fin (m + 1) → ℝ × ℝ := fun i =>
        ((v (i + 1)).1 - (v i).1, (v (i + 1)).2 - (v i).2)
      let n : Fin (m + 1) → ℝ × ℝ := fun i =>
        ((v (i + 1)).2 - (v i).2, -((v (i + 1)).1 - (v i).1))
      (∀ i : Fin (m + 1), (n i).1 * (e i).1 + (n i).2 * (e i).2 = 0) ∧
      (∀ i : Fin (m + 1), (n i).1 ^ 2 + (n i).2 ^ 2 = (e i).1 ^ 2 + (e i).2 ^ 2) ∧
      (∑ i : Fin (m + 1), (n i).1 = 0) ∧
      (∑ i : Fin (m + 1), (n i).2 = 0) := by
  sorry

end OMA.S_mo_320652
