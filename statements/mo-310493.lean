import Mathlib

/-! # Integrand in equivariant Atiyah–Patodi–Singer index theorem
https://mathoverflow.net/questions/310493

The isolated fixed-point spin Dirac factor is the spin supertrace divided by
the real determinant of `1 - dg`. In the exterior-algebra model of spinors,
a bit in each rotation plane records occupancy. Empty and occupied plane
weights are `μ⁻¹` and `μ`; the grading contributes minus for occupancy.
The two spin lifts differ by a central sign, absorbed on the first plane.
-/
namespace OMA.S_mo_310493
open scoped BigOperators Matrix
noncomputable def rotationPlane (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]
noncomputable def halfWeight (t : ℝ) : ℂ := Complex.exp ((t : ℂ) / 2 * Complex.I)
noncomputable def eigenvalue (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
noncomputable def spinSupertrace {n : ℕ} (t : Fin n → ℝ) (s : Bool) : ℂ := (if s then -1 else 1) * ∑ b : Fin n → Bool, ∏ j, if b j then -halfWeight (t j) else (halfWeight (t j))⁻¹
theorem main : ∀ (k : ℕ) (t : Fin (k+1) → ℝ) (s : Bool), (∀ j, eigenvalue (t j) ≠ 1) → ∃ μ : Fin (k+1) → ℂ, (∀ j, μ j = if s && (j == 0) then -halfWeight (t j) else halfWeight (t j)) ∧ (∀ j, μ j ^ 2 = eigenvalue (t j)) ∧ spinSupertrace t s / ((1 - Matrix.blockDiagonal (fun j => rotationPlane (t j))).det : ℝ) = ∏ j, μ j / (eigenvalue (t j) - 1) := by sorry
end OMA.S_mo_310493
