import Mathlib

/-!
# expectation involving normal pdf and Rayleigh distribution

Source: https://mathoverflow.net/questions/205906
Credit: @marcusbuffett

For nonnegative a and positive b and σ, the integral has an absolutely
convergent expansion in λ. The coefficient integrals are independent of λ.
For positive a they are scaled Tricomi integrals after substituting
u = a x² / b.
-/

open MeasureTheory Set

namespace OMA.S_mo_205906

noncomputable def kernel (a b σ x : ℝ) : ℝ :=
  x ^ 2 * Real.exp (-(x ^ 2 / σ ^ 2)) / (σ * Real.sqrt (a * x ^ 2 + b))

noncomputable def moment (a b σ : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), kernel a b σ x / (a * x ^ 2 + b) ^ n

noncomputable def tricomiKernelIntegral (z : ℝ) (n : ℕ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.sqrt u * Real.exp (-(z * u)) /
    (Real.sqrt (1 + u) * (1 + u) ^ n)

theorem main : ∀ (a b σ l : ℝ), 0 ≤ a → 0 < b → 0 < σ →
    (HasSum (fun n : ℕ ↦ (1 / (2 * Real.pi)) * ((-l) ^ n / (n.factorial : ℝ) * moment a b σ n))
      ((1 / (2 * Real.pi)) *
        (∫ x in Ioi (0 : ℝ), kernel a b σ x * Real.exp (-l / (a * x ^ 2 + b))))) ∧
    (0 < a → ∀ n : ℕ,
      let c := b / a
      moment a b σ n = c * Real.sqrt c / (2 * σ * Real.sqrt b * b ^ n) *
        tricomiKernelIntegral (c / σ ^ 2) n) := by
  sorry

end OMA.S_mo_205906
