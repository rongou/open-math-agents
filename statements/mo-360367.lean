import Mathlib

namespace OMA.S_mo_360367

/-- Smooth vector fields on the plane `ℝ × ℝ` whose `∂_y`-component vanishes on `x < 0`. -/
def IsHalfPlaneVF (v : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) v ∧ ∀ p : ℝ × ℝ, p.1 < 0 → (v p).2 = 0

/--
MathOverflow 360367 (Answer 0): The smooth vector fields `f(x,y) ∂_x + g(x,y) ∂_y` on
the plane with `g = 0` for `x < 0` form a `C^∞(ℝ²)`-submodule of all smooth vector fields,
whose fiber evaluation image is the 1-dimensional subspace `{w | w.2 = 0}` for `x < 0`
and the full 2-dimensional space `ℝ × ℝ` for `x > 0` (so no constant local rank exists
near the vertical axis `x = 0`).
-/
theorem main :
    (IsHalfPlaneVF 0 ∧
      (∀ u v, IsHalfPlaneVF u → IsHalfPlaneVF v → IsHalfPlaneVF (u + v)) ∧
      (∀ (h : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ × ℝ),
        ContDiff ℝ (⊤ : ℕ∞) h → IsHalfPlaneVF v → IsHalfPlaneVF (fun p => h p • v p))) ∧
    (∀ p : ℝ × ℝ, p.1 < 0 →
      { w : ℝ × ℝ | ∃ v, IsHalfPlaneVF v ∧ v p = w } = { w : ℝ × ℝ | w.2 = 0 }) ∧
    (∀ p : ℝ × ℝ, 0 < p.1 →
      { w : ℝ × ℝ | ∃ v, IsHalfPlaneVF v ∧ v p = w } = Set.univ) := by
  sorry

end OMA.S_mo_360367
