import Mathlib
/-! # Thermodynamic limit and Gaussian measures
https://mathoverflow.net/questions/353031
-/
namespace OMA.S_mo_353031
open MeasureTheory Filter Topology
abbrev Site (d : ℕ) := Fin d → ℤ
noncomputable def extend {d : ℕ} (L : Finset (Site d)) (x : ↥L → ℝ) (i : Site d) : ℝ := if h : i ∈ L then x ⟨i,h⟩ else 0
/-- For a Kolmogorov extension, zero-extended finite volumes converge against all bounded continuous observables (in particular cylindrical Fourier tests). No Gaussian-specific assumption is required. -/
theorem main : ∀ (d : ℕ), 0 < d → ∀ (L : ℕ → Finset (Site d)), Monotone L → (∀ i, ∃ n, i ∈ L n) → ∀ (μ : Measure (Site d → ℝ)) [IsProbabilityMeasure μ] (ν : (s : Finset (Site d)) → Measure (↥s → ℝ)), (∀ s : Finset (Site d), μ.map (fun x (i : ↥s) => x i.val) = ν s) → ∀ F : BoundedContinuousFunction (Site d → ℝ) ℂ, Tendsto (fun n => ∫ x, F (extend (L n) x) ∂ν (L n)) atTop (𝓝 (∫ x, F x ∂μ)) := by sorry
end OMA.S_mo_353031
