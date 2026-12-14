import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral Duhamel representation and L²/H⁻¹ bounds for the wave equation

Source: https://mathoverflow.net/questions/378927
Credit: @yhay81

The question asks how to derive the `C(0, T; L²(Ω)) ∩ C¹(0, T; H⁻¹(Ω))`
regularity estimates for the wave equation with boundary forcing from the
spectral mode ODE `u_k''(t) + λ_k u_k(t) = g_k(t)` with `u_k(0) = u_k'(0) = 0`.

For any eigenvalue `λ > 0` (`ω = √λ > 0`) and continuous forcing `g : ℝ → ℝ`,
we define the Duhamel mode solution
`u(t) = (1 / √λ) ∫_0^t sin(√λ (t - s)) g(s) ds`
and its derivative
`v(t) = ∫_0^t cos(√λ (t - s)) g(s) ds`,
and prove:
1. Initial conditions `u(0) = 0`, `v(0) = 0`;
2. Exact ODE: `HasDerivAt u (v t) t` and `HasDerivAt v (g t - λ * u t) t`
   (i.e. `u''(t) + λ u(t) = g(t)`);
3. Uniform modewise `L²` and `H⁻¹` energy bounds for all `t ≥ 0`:
   `(u t)^2 ≤ (t / λ) * ∫ s in 0..t, (g s)^2` and
   `(v t)^2 / λ ≤ (t / λ) * ∫ s in 0..t, (g s)^2`.
-/

open MeasureTheory

namespace OMA.S_mo_378927

/-- Spectral Duhamel mode solution `u(t) = (1 / √λ) ∫_0^t sin(√λ (t - s)) g(s) ds`. -/
noncomputable def duhamelU (lam : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / Real.sqrt lam) * ∫ s in (0 : ℝ)..t, Real.sin (Real.sqrt lam * (t - s)) * g s

/-- Time derivative of the Duhamel mode solution `v(t) = ∫_0^t cos(√λ (t - s)) g(s) ds`. -/
noncomputable def duhamelV (lam : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.cos (Real.sqrt lam * (t - s)) * g s

theorem main :
    ∀ (lam : ℝ), 0 < lam →
      ∀ (g : ℝ → ℝ), Continuous g →
        duhamelU lam g 0 = 0 ∧
        duhamelV lam g 0 = 0 ∧
        (∀ t : ℝ, HasDerivAt (duhamelU lam g) (duhamelV lam g t) t) ∧
        (∀ t : ℝ, HasDerivAt (duhamelV lam g) (g t - lam * duhamelU lam g t) t) ∧
        (∀ t : ℝ, 0 ≤ t →
          (duhamelU lam g t) ^ 2 ≤ (t / lam) * ∫ s in (0 : ℝ)..t, (g s) ^ 2 ∧
          (duhamelV lam g t) ^ 2 / lam ≤ (t / lam) * ∫ s in (0 : ℝ)..t, (g s) ^ 2) := by
  sorry

end OMA.S_mo_378927
