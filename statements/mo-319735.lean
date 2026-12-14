import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Parabolic regularity for the 2D heat equation with L^q initial data
Source: https://mathoverflow.net/questions/319735
Credit: @yhay81

The question asks whether the 2D Navier-Stokes vorticity equation satisfies a parabolic
regularity estimate analogous to the proposed heat-equation bound
‖u_t‖_{L^q_t L^q_x} + ‖Δ u‖_{L^q_t L^q_x} ≤ C (‖f‖_{L^q_t L^q_x} + ‖u_0‖_{L^q_x}).
Even for the homogeneous 2D linear heat equation u_t - Δ u = 0 (f = 0) on (0, T) × (0, π)^2
with homogeneous Dirichlet boundary conditions, this L^q_t L^q_x estimate with L^q initial
data is false for q > 1 (the true maximal-regularity trace space requires Besov regularity
B^{2 - 2/q}_{q,q}, not merely L^q). We state the proposed inequality for f = 0 and disprove it.
-/
namespace OMA.S_mo_319735

theorem main :
    ∀ (T : ℝ), 0 < T →
    ∀ (q : ℝ), 1 < q →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : ℝ → ℝ → ℝ → ℝ),
        (∀ t x y : ℝ,
          deriv (fun s => u s x y) t -
            (deriv (fun r => deriv (fun s => u t s y) r) x +
             deriv (fun r => deriv (fun s => u t x s) r) y) = 0) →
        (∀ t x y : ℝ, (x = 0 ∨ x = Real.pi ∨ y = 0 ∨ y = Real.pi) → u t x y = 0) →
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
            |deriv (fun s => u s x y) t| ^ q) ^ (1 / q) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
            |deriv (fun r => deriv (fun s => u t s y) r) x +
             deriv (fun r => deriv (fun s => u t x s) r) y| ^ q) ^ (1 / q) ≤
          C * (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, |u 0 x y| ^ q) ^ (1 / q) := by
  sorry

end OMA.S_mo_319735
