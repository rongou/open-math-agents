import Mathlib
/-! # Algebraic curves that enclose and exclude given points in the plane
https://mathoverflow.net/questions/233454 -/
namespace OMA.S_mo_233454
abbrev Plane := ℝ × ℝ
noncomputable def value (p : MvPolynomial (Fin 2) ℝ) (z : Plane) := MvPolynomial.eval ![z.1,z.2] p
def rad (z : Plane) := z.1^2 + z.2^2
theorem main : ∀ (R G : Finset Plane), Disjoint R G → ∃ (p : MvPolynomial (Fin 2) ℝ) (h : Plane ≃ₜ Plane), p.totalDegree ≤ 2*(R.card+G.card+1) ∧ (∀ z, value p z = 0 ↔ rad (h z) = 1) ∧ (∀ z ∈ G, rad (h z) ≤ 1) ∧ (∀ z ∈ R, 1 < rad (h z)) := by sorry
end OMA.S_mo_233454
