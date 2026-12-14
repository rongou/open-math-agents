import Mathlib
/-! # Regularity of stochastic heat equation
Source: https://mathoverflow.net/questions/461229

A Fourier-mode example of the parabolic tradeoff. For spatial frequency k,
the heat multiplier has time derivative -k² times itself, while cos(k x)
has second spatial derivative -k² times itself. The stationary white-noise
convolution has covariance given by the L² inner product of its deterministic
kernels below (the Wiener isometry interpretation). Its covariance drops by
exactly exp(-1) at time lag 1/k², for spatial scale 1/k.
-/
namespace OMA.S_mo_461229
open MeasureTheory
 theorem main : ∀ k : ℝ, 0 < k →
    (∀ t : ℝ, HasDerivAt (fun r : ℝ => Real.exp (-(k^2) * r))
      (-(k^2) * Real.exp (-(k^2) * t)) t) ∧
    (∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.cos (k*y))
      (-k * Real.sin (k*x)) x ∧
      HasDerivAt (fun y : ℝ => -k * Real.sin (k*y))
      (-(k^2) * Real.cos (k*x)) x) ∧
    (∀ s t : ℝ, s ≤ t →
      (∫ r in Set.Iic s, Real.exp (-(k^2)*(t-r)) *
        Real.exp (-(k^2)*(s-r))) = Real.exp (-(k^2)*(t-s)) / (2*k^2)) ∧
    ((∫ r in Set.Iic (0 : ℝ), Real.exp (-(k^2)*(1/k^2-r)) *
      Real.exp (-(k^2)*(0-r))) = Real.exp (-1) / (2*k^2)) := by sorry
end OMA.S_mo_461229
