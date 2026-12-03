import Mathlib

/-!
# A curved hypersurface pushforward can lose all Fourier decay

Source: https://mathoverflow.net/questions/383561, by Jacob Denson.
This counterexample statement uses the graph criterion for nonzero Gaussian curvature:
the Hessian of the height has nonzero determinant. Frequencies use the supremum norm
on finite-dimensional coordinate space, equivalent to the Euclidean norm.
-/

namespace OMA.S_mo_383561
open MeasureTheory Set
noncomputable section

abbrev Space (d : ℕ) := Fin d → ℝ
def transform {d : ℕ} (μ : Measure (Space d)) (ξ : Space d) : ℂ :=
  ∫ x, Complex.exp ((-2 * Real.pi * ∑ i, ξ i * x i : ℝ) * Complex.I) ∂μ

def graph (f : Space 3 → ℝ) (x : Space 3) : Space 4 := Fin.snoc x (f x)

def hess (f : Space 3 → ℝ) (x : Space 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single j 1)

/-- The input measure has polynomial Fourier decay; the graph image has Fourier
coefficient of absolute value one at every vertical frequency. -/
theorem main :
    ∃ (μ : Measure (Space 3)) (f : Space 3 → ℝ), IsProbabilityMeasure μ ∧
      (∃ K : Set (Space 3), IsCompact K ∧ (∀ x ∈ K, ∀ i, 0 < x i ∧ x i < 1) ∧ μ Kᶜ = 0) ∧
      ContDiff ℝ ⊤ f ∧
      (∀ x : Space 3, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → (hess f x).det ≠ 0) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ ξ : Space 3, 1 ≤ ‖ξ‖ →
        ‖transform μ ξ‖ ≤ C / Real.sqrt ‖ξ‖) ∧
      (∀ t : ℝ, ‖transform (μ.map (graph f)) (Pi.single (3 : Fin 4) t)‖ = 1) := by
  sorry

end
end OMA.S_mo_383561
