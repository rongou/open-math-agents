import Mathlib
/-! # Intersecting surface on pseudosphere
https://mathoverflow.net/questions/344954 -/
namespace OMA.S_mo_344954
noncomputable section
abbrev Point := ℝ × ℝ × ℝ
def embed (x y z : ℝ) : Point := (Real.cos x / y, Real.sin x / y, z)
def horn (u v : ℝ) := embed v (Real.cosh u) (u - Real.tanh u)
/-- In the half-plane chart (v, cosh u), the affinely parametrized geodesic equations. -/
def Geodesic (x y : ℝ → ℝ) (t : ℝ) : Prop :=
  y t * deriv (deriv x) t = 2 * deriv x t * deriv y t ∧
  y t * deriv (deriv y) t = (deriv y t)^2 - (deriv x t)^2
def curtain (x y : ℝ → ℝ) : Set Point := {p | ∃ t z, 1 < y t ∧ p = embed (x t) (y t) z}
/-- The entire regular intersection is the lift to the two sheets of the indicated geodesic, restricted to the chart y > 1. -/
def CutsAlong (S : Set Point) (x y : ℝ → ℝ) : Prop :=
  ({p | ∃ u v, u ≠ 0 ∧ p = horn u v} ∩ S = {p | ∃ t u, u ≠ 0 ∧ Real.cosh u = y t ∧ p = horn u (x t)}) ∧
  ∀ t, 1 < y t → Geodesic x y t
theorem main :
  (∀ u du dv : ℝ, ((Real.sinh u / Real.cosh u^2 * du)^2 + (dv / Real.cosh u)^2 + ((1 - 1 / Real.cosh u^2) * du)^2) = ((Real.sinh u * du)^2 + dv^2) / Real.cosh u^2) ∧
  (∀ a : ℝ, CutsAlong (curtain (fun _ => a) Real.exp) (fun _ => a) Real.exp) ∧
  (∀ a r : ℝ, 1 < r → let x := fun s => a + r * Real.tanh s; let y := fun s => r / Real.cosh s; CutsAlong (curtain x y) x y) := by sorry
end
end OMA.S_mo_344954
