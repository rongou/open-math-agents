import Mathlib
/-! # Geometry of the positive definite cone, versus homogenization of elliptic PDEs
https://mathoverflow.net/questions/261512

Necessary dimension-one instance of the proposed construction. The unit torus is represented by its half-open fundamental cell. In dimension one the integrated weak equation says the flux is a.e. constant. For unit mean gradient this constant is the effective coefficient.
-/
namespace OMA.S_mo_261512
open MeasureTheory Set
open scoped Classical
noncomputable def cell : Measure ℝ := volume.restrict (Ico 0 1)
theorem main : ∀ a b : ℝ, 0 < a → 0 < b → ∃ E : Set ℝ, MeasurableSet E ∧ cell.real E = 1/2 ∧ cell.real Eᶜ = 1/2 ∧ ∃ g : ℝ → ℝ, (∫ x, g x ∂cell) = 1 ∧ (∀ᵐ x ∂cell, (if x ∈ E then a else b) * g x = Real.sqrt (a*b)) := by sorry
end OMA.S_mo_261512
