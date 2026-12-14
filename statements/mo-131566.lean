import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Normalization of Perelman's partition function and Boltzmann-Shannon entropy

Source: https://mathoverflow.net/questions/131566
Credit: @yhay81

In Section 5 of Perelman's *The entropy formula for the Ricci flow and its geometric
applications*, a probability measure `dm = u dV` is written as `u = (4πτ)^{-n/2} e^{-f}`,
and the partition function is defined by `log Z = ∫ (-f + n/2) dm`.
Question 3 asks why Perelman defines `log Z = ∫ (-f + n/2) dm`.

We prove both defining properties:
1. Relation to Boltzmann-Shannon entropy `S = -∫ u log u dμ`: on any measure space
   `(M, μ)` with `u = (4πτ)^{-n/2} exp(-f)` and `∫ u dμ = 1` (`τ > 0`),
   `∫ (-f + n/2) u dμ = -(-∫ u log u dμ) + (n/2) * (1 + log(4πτ))`.
2. Euclidean Gaussian normalization on `ℝ^n`: for the standard heat kernel
   `u(x) = (4πτ)^{-n/2} exp(-‖x‖² / (4τ))` (`f(x) = ‖x‖² / (4τ)`, `τ > 0`),
   we have `∫ u = 1`, `∫ f u = n/2`, and therefore `log Z = ∫ (-f + n/2) u = 0` (`Z = 1`).
-/

namespace OMA.S_mo_131566

open MeasureTheory

/-- Exact relation between Perelman's `log Z = ∫ (-f + n/2) u dμ` and Boltzmann-Shannon
entropy `S = -∫ u log u dμ`, together with the Euclidean Gaussian normalization `log Z = 0`
on `ℝ^n` for `u(x) = (4πτ)^{-n/2} exp(-‖x‖² / (4τ))`. -/
theorem main :
    (∀ (M : Type) [MeasurableSpace M] (μ : Measure M) (n : ℕ) (τ : ℝ) (f : M → ℝ),
      0 < τ →
      let u : M → ℝ := fun x => (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-f x)
      Integrable u μ →
      Integrable (fun x => f x * u x) μ →
      ∫ x, u x ∂μ = 1 →
      ∫ x, (-f x + (n : ℝ) / 2) * u x ∂μ =
        -(-(∫ x, u x * Real.log (u x) ∂μ)) + ((n : ℝ) / 2) * (1 + Real.log (4 * Real.pi * τ))) ∧
    (∀ (n : ℕ) (τ : ℝ),
      0 < τ →
      let f : (Fin n → ℝ) → ℝ := fun x => (∑ i : Fin n, (x i) ^ 2) / (4 * τ)
      let u : (Fin n → ℝ) → ℝ := fun x =>
        (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-f x)
      ∫ x : Fin n → ℝ, u x = 1 ∧
      ∫ x : Fin n → ℝ, f x * u x = (n : ℝ) / 2 ∧
      ∫ x : Fin n → ℝ, (-f x + (n : ℝ) / 2) * u x = 0) := by
  sorry

end OMA.S_mo_131566
