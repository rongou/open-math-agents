import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Unboundedness of u_t for the heat equation with bounded initial data
Source: https://mathoverflow.net/questions/159878
Credit: @yhay81

The question asks whether for a parabolic equation u' - div(g ∇ u) = f with bounded
coefficients and bounded forcing f, bounded initial data u_0 ∈ L^∞(Ω) implies
u' ∈ L^∞((0, T) × Ω). As noted in the comments, boundedness of u_t near t = 0 cannot
be expected merely from u_0 ∈ L^∞(Ω), even for the 1D homogeneous heat equation
u_t - u_{xx} = 0 (g = 1, f = 0) on (0, T) × (0, π) with homogeneous Neumann boundary
conditions u_x(t, 0) = u_x(t, π) = 0 and bounded initial data u_0.
We state the proposed implication (bounded initial data implies bounded u_t on
(0, T) × (0, π)) and disprove it using u(t, x) = ∑_{n=0}^∞ 2^{-n} e^{-4^n t} cos(2^n x).
-/
namespace OMA.S_mo_159878

theorem main :
    ∀ (T : ℝ), 0 < T →
    ∀ (u : ℝ → ℝ → ℝ),
      (∃ B : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, |u 0 x| ≤ B) →
      (∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
        deriv (fun s => u s x) t -
          deriv (fun r => deriv (fun y => u t y) r) x = 0) →
      (∀ t ∈ Set.Ioo (0 : ℝ) T,
        deriv (fun y => u t y) 0 = 0 ∧ deriv (fun y => u t y) Real.pi = 0) →
      ∃ M : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
        |deriv (fun s => u s x) t| ≤ M := by
  sorry

end OMA.S_mo_159878
