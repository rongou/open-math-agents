import Mathlib

/-!
# Clarification in a paper
Source: https://mathoverflow.net/questions/126017
The missing ingredient in the proposed factorization is the geodesic
equation, not a general identity for density curves. At a fixed time on
an affinely parametrized (-α)-geodesic, the corrected acceleration is
normal, i.e. a scalar multiple of the density. Normalization determines
this scalar and gives (A.19). Here q, v, acc are the density and its first
two time derivatives, and dp is one parameter derivative of p. The two
integral formulas assume differentiation under the integral sign, as in
the question (including the constant from the displayed divergence).
-/
namespace OMA.S_mo_126017
open MeasureTheory

theorem main : ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (α t c : ℝ) (q v acc p dp : X → ℝ) (R : ℝ → ℝ), α ^ 2 ≠ 1 →
    (∀ x, 0 < q x) → (∀ x, 0 < p x) →
    Integrable q μ → Integrable (fun x => v x ^ 2 / q x) μ →
    (∫ x, q x ∂μ) = 1 → (∫ x, acc x ∂μ) = 0 →
    (∀ x, acc x + ((α-1)/2) * (v x ^ 2 / q x) = c * q x) →
    let b := (1+α)/2
    let w := fun x => p x ^ (-b) * dp x
    R t = (-4/(1+α)) * ∫ x, w x * q x ^ b ∂μ →
    deriv (deriv R) t = -2 * ∫ x, w x * (q x ^ (b-1) * acc x +
      (b-1) * q x ^ (b-2) * v x ^ 2) ∂μ →
    deriv (deriv R) t = -((1-α^2)/4) * (∫ x, v x ^ 2 / q x ∂μ) * R t := by
  sorry
end OMA.S_mo_126017
