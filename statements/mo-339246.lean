import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuity in time of the Nehari functional for Liu's semilinear parabolic equation

Source: https://mathoverflow.net/questions/339246
Credit: @yhay81

The question asks whether the Nehari functional
`I(u(t)) = ‖∇u(t)‖_{L²}² - ∫ |u(t)|^{p+1} dx`
is continuous in time `t` for solutions of the semilinear parabolic equation
`u_t - Δu = u |u|^{p-1}` (`p > 1`) with homogeneous Dirichlet boundary conditions
`u = 0` on `∂Ω`.

For classical solutions on `[0, T] × [0, L]` with `u(t, 0) = u(t, L) = 0`, we prove:
1. The algebraic identity relating the Nehari functional `I` and the potential-well
   energy `J(t) = (1/2) ∫_0^L u_x² dx - (1/(p+1)) ∫_0^L |u|^{p+1} dx`:
   `I(t) = 2 J(t) - ((p - 1)/(p + 1)) ∫_0^L |u|^{p+1} dx`.
2. The energy-dissipation law `J(t) = J(0) - ∫_0^t (∫_0^L u_t(s, x)² dx) ds`.
3. Continuity in time `ContinuousOn I (Set.Icc 0 T)` (and `ContinuousOn J (Set.Icc 0 T)`).
-/

namespace OMA.S_mo_339246

open MeasureTheory

/-- Energy-dissipation law and continuity in time of the potential-well energy `J` and
Nehari functional `I` for 1D Dirichlet solutions of `u_t - u_{xx} = u |u|^{p-1}` (`p > 1`). -/
theorem main :
    ∀ (T L p : ℝ) (u u_t u_x u_xx u_tx : ℝ → ℝ → ℝ),
      0 < T → 0 < L → 1 < p →
      ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.Icc 0 L) →
      ContinuousOn (Function.uncurry u_t) (Set.Icc 0 T ×ˢ Set.Icc 0 L) →
      ContinuousOn (Function.uncurry u_x) (Set.Icc 0 T ×ˢ Set.Icc 0 L) →
      ContinuousOn (Function.uncurry u_xx) (Set.Icc 0 T ×ˢ Set.Icc 0 L) →
      ContinuousOn (Function.uncurry u_tx) (Set.Icc 0 T ×ˢ Set.Icc 0 L) →
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun s => u s x) (u_t t x) t) →
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun y => u t y) (u_x t x) x) →
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun y => u_x t y) (u_xx t x) x) →
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun s => u_x s x) (u_tx t x) t) →
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun y => u_t t y) (u_tx t x) x) →
      (∀ t ∈ Set.Icc 0 T, u_t t 0 = 0 ∧ u_t t L = 0) →
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L, u_t t x - u_xx t x = u t x * |u t x| ^ (p - 1)) →
      let J : ℝ → ℝ := fun t =>
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, u_x t x ^ 2) -
        (1 / (p + 1)) * (∫ x in (0 : ℝ)..L, |u t x| ^ (p + 1))
      let I : ℝ → ℝ := fun t =>
        (∫ x in (0 : ℝ)..L, u_x t x ^ 2) - (∫ x in (0 : ℝ)..L, |u t x| ^ (p + 1))
      (∀ t ∈ Set.Icc 0 T,
        I t = 2 * J t - ((p - 1) / (p + 1)) * (∫ x in (0 : ℝ)..L, |u t x| ^ (p + 1))) ∧
      (∀ t ∈ Set.Icc 0 T,
        J t = J 0 - ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, u_t s x ^ 2) ∧
      ContinuousOn J (Set.Icc 0 T) ∧
      ContinuousOn I (Set.Icc 0 T) := by
  sorry

end OMA.S_mo_339246
