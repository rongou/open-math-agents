import Mathlib

/-!
# What smoothing to use for PNT-like results?

Source: https://mathoverflow.net/questions/482665
Credit: @bufoproover

For a Dirichlet series with coefficients `a_n` indexed by positive integers
(for example, `a_n = μ(n)`), the aim is to estimate the sum over `n ≤ x`,
where `x > 0`. Suppose the Riemann hypothesis has been verified for the
nontrivial zeros `ρ` with `|Im ρ| ≤ T`. Replacing the sharp cutoff by a
real-valued weight `η` on `[0, ∞)` leads to the objective
`I = ∫₀^∞ |η(y) - 1_[0,1](y)| dy + κ ∫_T^∞ |Mη(1 + it)| dt`,
where `κ` is a positive constant depending on the series and the Mellin
transform uses the kernel `y^(s-1)`. The series and the zero verification
motivate the objective but do not enter the optimization itself.

The source asks for an optimal weight and the optimal value, or at least
for the optimal value within a constant factor. We state the latter
alternative: for each fixed `κ > 0`, the infimum is bounded above and below
by positive multiples of `1 / (1 + T)` for real `T ≥ 0`, with the constants
allowed to depend on `κ` but not on `T`. No attainment is required.

An admissible weight is smooth on the closed half-line, with derivatives
taken within that half-line, and both terms of the objective must be finite.
There are no sign, normalization, or support restrictions. In logarithmic
coordinates `g(u) = exp(u) η(exp(u))`, the cutoff becomes
`h(u) = exp(u) 1_{u ≤ 0}`. The first term is the Lebesgue integral of
`|g - h|` over the real line, and its finiteness is equivalent to
integrability of `g`. The second term still integrates over the one-sided
angular-frequency range `[T, ∞)`: `Mη(1 + it)` is Mathlib's Fourier transform
of the complex-valued copy of `g` evaluated at `-t / (2π)`.
-/

namespace OMA.S_mo_482665

open MeasureTheory
open scoped ContDiff FourierTransform

noncomputable def spectrumNorm (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ‖(𝓕 (fun u : ℝ => (g u : ℂ))) (-t / (2 * Real.pi))‖

def Admissible (T : ℝ) (g : ℝ → ℝ) : Prop :=
  (∃ η : ℝ → ℝ, ContDiffOn ℝ ∞ η (Set.Ici (0 : ℝ)) ∧
    ∀ u : ℝ, g u = Real.exp u * η (Real.exp u)) ∧
  Integrable g ∧
  IntegrableOn (spectrumNorm g) (Set.Ici T)

noncomputable def objective (κ T : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ u : ℝ, ‖g u - (Set.Iic (0 : ℝ)).indicator Real.exp u‖) +
    κ * (∫ t in Set.Ici T, spectrumNorm g t)

noncomputable def optimalValue (κ T : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ g : ℝ → ℝ, Admissible T g ∧ v = objective κ T g}

theorem main :
    ∀ κ : ℝ, 0 < κ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ T : ℝ, 0 ≤ T →
          c / (1 + T) ≤ optimalValue κ T ∧
            optimalValue κ T ≤ C / (1 + T) := by
  sorry

end OMA.S_mo_482665
