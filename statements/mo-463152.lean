import Mathlib
/-! # Harmonic maps of Euclidean space to the sphere
https://mathoverflow.net/questions/463152 -/
namespace OMA.S_mo_463152
abbrev E := Fin 3 → ℝ
/-- Coordinate partial derivative in standard Cartesian coordinates. -/
noncomputable def partialD (f : E → ℝ) (i : Fin 3) (x : E) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)
/-- A smooth example on space punctured at the origin, expressed via the extrinsic
harmonic map equation for the round unit sphere in Cartesian coordinates. -/
theorem main : ∃ u : E → E,
    ContDiffOn ℝ ⊤ u ({0}ᶜ : Set E) ∧
    (∀ x ≠ 0, ∑ a, (u x a)^2 = 1) ∧
    (∀ x ≠ 0, ∀ a, (∑ i, partialD (partialD (fun y => u y a) i) i x) +
      (∑ i, ∑ b, (partialD (fun y => u y b) i x)^2) * u x a = 0) ∧
    ∃ x ≠ 0, ∃ y ≠ 0, u x ≠ u y := by sorry
end OMA.S_mo_463152
