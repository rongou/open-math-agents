import Mathlib
/-! # Maximal dimension of integral manifolds: higher-codimension conjecture
https://mathoverflow.net/questions/372628

Test the proposed ceil(k/2) bound for smooth rank-three distributions presented as graphs over three base coordinates. An integral surface is locally parametrizable by two distinct base coordinates: projection to the base is injective on the distribution, so some two-coordinate minor is invertible.
-/
namespace OMA.S_mo_372628
open scoped ContDiff
abbrev V := Fin 3 → ℝ
abbrev W := Fin 3 × Fin 3 → ℝ
abbrev P := ℝ × ℝ
def Surface (A : V × W → V →L[ℝ] W) (p : V × W) : Prop :=
  ∃ (U : Set P) (x : P → V) (z : P → W) (i j : Fin 3), i ≠ j ∧ IsOpen U ∧ (p.1 i,p.1 j) ∈ U ∧ (x (p.1 i,p.1 j),z (p.1 i,p.1 j)) = p ∧ ContDiffOn ℝ ∞ x U ∧ ContDiffOn ℝ ∞ z U ∧ ∀ t ∈ U, x t i = t.1 ∧ x t j = t.2 ∧ ∀ v, fderiv ℝ z t v = A (x t,z t) (fderiv ℝ x t v)
theorem main : ∀ A : V × W → V →L[ℝ] W, ContDiff ℝ ∞ A → ∀ p, Surface A p := by sorry
end OMA.S_mo_372628
