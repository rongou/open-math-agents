import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic

/-!
# Zeros of Hilbert series of affine toric varieties

Source: https://mathoverflow.net/questions/236043 (question body, first paragraph: the dual cone
`C°` of a cone `C ⊆ ℝ^m` and its lattice monoid `ℤ^m ∩ C°` defining the coordinate ring
`ℂ[ℤ^m ∩ C°]` of the affine toric variety).
Credit: @yhay81

For any subset `C : Set (EuclideanSpace ℝ (Fin m))`, define its dual cone
`dualCone C := {y | ∀ x ∈ C, 0 ≤ inner ℝ x y}`. We state that:
1. `dualCone C` is closed (`IsClosed (dualCone C)`),
2. `dualCone C` is convex (`Convex ℝ (dualCone C)`),
3. `dualCone C` is a convex cone (contains `0`, closed under nonnegative scalar multiplication and
   addition),
4. the lattice points `{a : Fin m → ℤ | WithLp.toLp 2 (fun i => (a i : ℝ)) ∈ dualCone C}` form
   an `AddSubmonoid (Fin m → ℤ)`.

Not stated here: the multivariate Hilbert series `S` of `X` and the main question about the
geometric properties and zeros of its rational function sum `σ`.
-/

namespace OMA.S_mo_236043

/-- The dual cone `C° = {y ∈ ℝ^m | ∀ x ∈ C, ⟪x, y⟫ ≥ 0}`. -/
def dualCone {m : ℕ} (C : Set (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | ∀ x ∈ C, 0 ≤ inner ℝ x y}

theorem main :
    ∀ (m : ℕ) (C : Set (EuclideanSpace ℝ (Fin m))),
      IsClosed (dualCone C) ∧
      Convex ℝ (dualCone C) ∧
      (0 ∈ dualCone C) ∧
      (∀ y ∈ dualCone C, ∀ r : ℝ, 0 ≤ r → r • y ∈ dualCone C) ∧
      (∀ y ∈ dualCone C, ∀ z ∈ dualCone C, y + z ∈ dualCone C) ∧
      (∃ M : AddSubmonoid (Fin m → ℤ),
        ∀ a : Fin m → ℤ, a ∈ M ↔ WithLp.toLp 2 (fun i : Fin m => (a i : ℝ)) ∈ dualCone C) := by
  sorry

end OMA.S_mo_236043
