import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Coupled energy dissipation for the wave equation with dynamical boundary condition

Source: https://mathoverflow.net/questions/292943

The asker considers the coupled wave equation with dynamical boundary condition:
`u_{tt} - Δu = 0` in `Ω × (0, T)`, `u = 0` on `Γ_0`, `u = w` on `Γ_1`, and
`w_{tt} - Δ_T w + ∂_ν u + w_t = 0` on `Γ_1`, and asks how to choose the Faedo-Galerkin function
space for proving existence.

This statement formalizes the coupled energy dissipation identity in the 1D model `Ω = [0, L]`
(`Γ_0 = {0}`, `Γ_1 = {L}`): for a classical solution `(u, w)` satisfying `u_{tt} = u_{xx}`,
`u_t(t, 0) = 0`, `u_t(t, L) = w'(t)` (the coupled trace constraint `u|_{Γ_1} = w`), and
`w''(t) + u_x(t, L) + w'(t) = 0`, the coupled energy
`E(t) = (1/2) ∫_0^L (u_t(t, x)² + u_x(t, x)²) dx + (1/2) (w'(t))²`
satisfies the exact dissipation law
`E(t) - E(0) = - ∫_0^t (w'(s))² ds ≤ 0`,
showing in particular `E(t) ≤ E(0)` and demonstrating how the coupled trace condition `u_t(t, L) = w'(t)`
cancels the boundary flux `w'(t) u_x(t, L)` in the a priori Faedo-Galerkin energy estimate.

Credit: @yhay81

Not stated: the multidimensional Laplace-Beltrami term `-Δ_T w`, construction of the Galerkin
basis in `{(u, w) ∈ H^1_{Γ_0}(Ω) × H^1_0(Γ_1) | u|_{Γ_1} = w}`, or weak limit passage.
-/

namespace OMA.S_mo_292943

noncomputable def coupledEnergy (L : ℝ) (u_t u_x : ℝ → ℝ → ℝ) (w' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, (u_t t x ^ 2 + u_x t x ^ 2)) + (1 / 2 : ℝ) * (w' t) ^ 2

theorem main :
    ∀ (L t : ℝ) (u_t u_tt u_x u_xx u_tx : ℝ → ℝ → ℝ) (w' w'' : ℝ → ℝ),
      0 ≤ L → 0 ≤ t →
      (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x ∈ Set.Icc (0 : ℝ) L,
        HasDerivAt (fun r => u_t r x) (u_tt s x) s) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x ∈ Set.Icc (0 : ℝ) L,
        HasDerivAt (fun r => u_x r x) (u_tx s x) s) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x ∈ Set.Icc (0 : ℝ) L,
        HasDerivAt (fun y => u_t s y) (u_tx s x) x) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x ∈ Set.Icc (0 : ℝ) L,
        HasDerivAt (fun y => u_x s y) (u_xx s x) x) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt w' (w'' s) s) →
      ContinuousOn (fun z : ℝ × ℝ => u_t z.1 z.2 * u_tt z.1 z.2 + u_x z.1 z.2 * u_tx z.1 z.2)
        (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) L) →
      ContinuousOn (fun x => u_t t x ^ 2 + u_x t x ^ 2) (Set.Icc (0 : ℝ) L) →
      ContinuousOn (fun x => u_t 0 x ^ 2 + u_x 0 x ^ 2) (Set.Icc (0 : ℝ) L) →
      ContinuousOn w' (Set.Icc (0 : ℝ) t) →
      ContinuousOn w'' (Set.Icc (0 : ℝ) t) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x ∈ Set.Icc (0 : ℝ) L, u_tt s x = u_xx s x) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, u_t s 0 = 0 ∧ u_t s L = w' s) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, w'' s + u_x s L + w' s = 0) →
      coupledEnergy L u_t u_x w' t - coupledEnergy L u_t u_x w' 0 =
        -(∫ s in (0 : ℝ)..t, (w' s) ^ 2) ∧
      coupledEnergy L u_t u_x w' t ≤ coupledEnergy L u_t u_x w' 0 := by
  sorry

end OMA.S_mo_292943
