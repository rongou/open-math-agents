import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Boundedness for resolvents of perturbed operators (mo-248436)

Formalization of the boundedness and unboundedness criteria for resolvents of
first-order differential and pseudodifferential perturbations `(∂_x + f)⁻¹` and
`(H ∂_x + f)⁻¹` on `L²(ℝ)`:
1. Coercive `L²(ℝ)` resolvent bound for `(∂_x + f)⁻¹` when `f` is bounded,
   continuous, and uniformly bounded away from zero with constant sign
   (`f(x) ≥ c > 0` or `f(x) ≤ -c < 0`).
2. Exact integrating-factor inversion formula for `(∂_x + f) u = g`.
3. Unboundedness of `∂_x⁻¹` on `L²(ℝ)`, and breakdown of injectivity for a
   bounded smooth sign-changing potential (`f(x) = tanh x`, kernel `sech x ∈ L²(ℝ)`).
4. Fourier-side `L²(ℝ)` coercivity of `(H ∂_x + c)⁻¹` (`c > 0`, symbol `|ξ| + c`)
   and unboundedness of `(H ∂_x)⁻¹` (symbol `|ξ|`).
-/

namespace OMA.S_mo_248436

theorem main :
    (∀ (c : ℝ) (f u u' : ℝ → ℝ),
      0 < c →
      Continuous f →
      (∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M) →
      ((∀ x : ℝ, c ≤ f x) ∨ (∀ x : ℝ, f x ≤ -c)) →
      (∀ x : ℝ, HasDerivAt u (u' x) x) →
      Continuous u' →
      Filter.Tendsto u Filter.atTop (nhds 0) →
      Filter.Tendsto u Filter.atBot (nhds 0) →
      MeasureTheory.Integrable (fun x : ℝ => u x ^ 2) →
      MeasureTheory.Integrable (fun x : ℝ => (u' x + f x * u x) ^ 2) →
      c ^ 2 * ∫ x : ℝ, u x ^ 2 ≤ ∫ x : ℝ, (u' x + f x * u x) ^ 2) ∧
    (∀ (f g u u' : ℝ → ℝ),
      Continuous f →
      Continuous g →
      (∀ x : ℝ, HasDerivAt u (u' x) x) →
      (∀ x : ℝ, u' x + f x * u x = g x) →
      ∀ x₀ x : ℝ,
        u x = Real.exp (-(∫ t in (0 : ℝ)..x, f t)) *
          (Real.exp (∫ t in (0 : ℝ)..x₀, f t) * u x₀ +
            ∫ t in x₀..x, Real.exp (∫ s in (0 : ℝ)..t, f s) * g t)) ∧
    (∀ C : ℝ, ∃ u u' : ℝ → ℝ,
      (∀ x : ℝ, HasDerivAt u (u' x) x) ∧
      Continuous u' ∧
      Filter.Tendsto u Filter.atTop (nhds 0) ∧
      Filter.Tendsto u Filter.atBot (nhds 0) ∧
      MeasureTheory.Integrable (fun x : ℝ => u x ^ 2) ∧
      MeasureTheory.Integrable (fun x : ℝ => u' x ^ 2) ∧
      C * ∫ x : ℝ, u' x ^ 2 < ∫ x : ℝ, u x ^ 2) ∧
    (∃ f u u' : ℝ → ℝ,
      Continuous f ∧
      (∀ x : ℝ, |f x| < 1) ∧
      (∀ x : ℝ, HasDerivAt u (u' x) x) ∧
      Continuous u' ∧
      Filter.Tendsto u Filter.atTop (nhds 0) ∧
      Filter.Tendsto u Filter.atBot (nhds 0) ∧
      MeasureTheory.Integrable (fun x : ℝ => u x ^ 2) ∧
      0 < ∫ x : ℝ, u x ^ 2 ∧
      ∀ x : ℝ, u' x + f x * u x = 0) ∧
    (∀ (c : ℝ) (uhat : ℝ → ℂ),
      0 < c →
      MeasureTheory.Integrable (fun ξ : ℝ => ‖((|ξ| + c : ℝ) : ℂ) * uhat ξ‖ ^ 2) →
      c ^ 2 * ∫ ξ : ℝ, ‖uhat ξ‖ ^ 2 ≤ ∫ ξ : ℝ, ‖((|ξ| + c : ℝ) : ℂ) * uhat ξ‖ ^ 2) ∧
    (∀ C : ℝ, ∃ uhat : ℝ → ℂ,
      Continuous uhat ∧
      MeasureTheory.Integrable (fun ξ : ℝ => ‖uhat ξ‖ ^ 2) ∧
      MeasureTheory.Integrable (fun ξ : ℝ => ‖((|ξ| : ℝ) : ℂ) * uhat ξ‖ ^ 2) ∧
      C * ∫ ξ : ℝ, ‖((|ξ| : ℝ) : ℂ) * uhat ξ‖ ^ 2 < ∫ ξ : ℝ, ‖uhat ξ‖ ^ 2) := by
  sorry

end OMA.S_mo_248436
