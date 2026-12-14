import Mathlib

/-!
# Smoothness and decay correspondence for Laplace transform

Source: https://mathoverflow.net/questions/371226
Credit: @marcusbuffett

If the input grows at most exponentially at infinity and vanishes like
t^α at zero, its unilateral Laplace transform decays at least at power
α+1 as the real part of the frequency tends to infinity. The estimate
is uniform in the imaginary part. The power is attained by the
corresponding exponential times power input on the real axis.
-/

open MeasureTheory Set

namespace OMA.S_mo_371226

noncomputable def laplace (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * f t

theorem main :
    (∀ (f : ℝ → ℂ), Measurable f → ∀ (C α b : ℝ), 0 ≤ C → -1 < α →
      (∀ t > 0, ‖f t‖ ≤ C * (t ^ α * Real.exp (b * t))) →
      ∀ z : ℂ, b < z.re →
      ‖laplace f z‖ ≤ C * ((1 / (z.re - b)) ^ (α + 1) * Real.Gamma (α + 1))) ∧
    (∀ α b σ : ℝ, -1 < α → b < σ →
      laplace (fun t ↦ ((t ^ α * Real.exp (b * t) : ℝ) : ℂ)) (σ : ℂ) =
        ((1 / (σ - b)) ^ (α + 1) * Real.Gamma (α + 1) : ℝ)) := by
  sorry

end OMA.S_mo_371226
