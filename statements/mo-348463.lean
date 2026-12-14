import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Numerical evaluation of KL divergence for SDE

Source: https://mathoverflow.net/questions/348463
Credit: @yhay81

For the SDE `dX_t = v(X_t) dt + dW_t`, the Euler-Maruyama one-step transition density
from state `x` with drift `v` and step size `dt > 0` is the Gaussian
`p(x + v * dt, dt; y) = (2 π dt)^(-1/2) exp(-(y - (x + v * dt))^2 / (2 dt))`,
while the zero-drift Brownian transition density is `p(x, dt; y)`.

We prove that the exact one-step Kullback-Leibler divergence
`D_KL(p(x + v * dt, dt) ‖ p(x, dt)) = ∫ y, p(x + v * dt, dt; y) * log (p(x + v * dt, dt; y) / p(x, dt; y))`
equals `(1 / 2) * v ^ 2 * dt` (eliminating the stochastic-integral term `∫ v dW` in
numerical quadrature), while `D_KL(p(x + v * dt, dt) ‖ p(x + v * dt, dt)) = 0`
(correcting the typo `P_v ‖ P_v` in the question).
-/

namespace OMA.S_mo_348463

noncomputable def gaussDensity (m dt y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * dt))⁻¹ * Real.exp (-((y - m) ^ 2) / (2 * dt))

theorem main :
    ∀ (x v dt : ℝ), 0 < dt →
      (∫ y : ℝ, gaussDensity (x + v * dt) dt y *
        Real.log (gaussDensity (x + v * dt) dt y / gaussDensity x dt y)) =
          (1 / 2 : ℝ) * v ^ 2 * dt ∧
      (∫ y : ℝ, gaussDensity (x + v * dt) dt y *
        Real.log (gaussDensity (x + v * dt) dt y / gaussDensity (x + v * dt) dt y)) = 0 := by
  sorry

end OMA.S_mo_348463
