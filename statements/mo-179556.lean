import Mathlib

/-!
# Interpolation between L^1 and Sobolev Space

Source https://mathoverflow.net/questions/179556, asked by TBS.
Credit @evnsnclr.

For every pair of real orders `0 < α ≤ β`, there is a constant depending only on those
orders that bounds the `L^(2β/(2β−α))` norm of `D^α f` by the product of the `L^1` norm
of `f` to the power `1−α/β` and the `L^2` norm of `D^β f` to the power `α/β`.

The opening sentence specifies fractional differentiation on the real line. We use the
standard homogeneous convention `D^s = (−Δ)^(s/2)`, with symbol `|2πξ|^s` in Mathlib's
Fourier normalization. The displayed norms use Lebesgue measure. We use complex-valued
functions, which include real-valued inputs and give an equivalent estimate up to the
constant by taking real and imaginary parts. The displayed right-hand side specifies
all `L^1` inputs for which the order-`β` derivative is represented by an `L^2` function.
The left-hand side asserts both that the order-`α` derivative has a representative in the
stated `L^p` space and that its norm obeys the bound. The endpoint `α = β` is included as
in the stated order range, with a zeroth power interpreted as `1`, including at zero.

Not stated here: the closing requests for a reference and a proof technique, since the
proposition is the displayed inequality.

Resolution https://mathoverflow.net/a/288016, citing Brezis and Mironescu.

Numerical controls used `f(x) = exp(−π(a x)^2)` at `a = 1, 2`. At `(α, β) = (1/2, 1)`,
cosine quadrature and the Plancherel formula for the `L^2` norm gave the same ratio of
the left-hand norm to the right-hand product at both scales, about `0.964` with the
left-hand integral truncated at `|a x| = 32` (about `0.959` at `16`). At `(2, 2)`,
quadrature of the ordinary second derivative agreed with the Fourier-side `L^2` norm
at both scales, giving ratio `1` to numerical precision.
-/

namespace OMA.S_mo_179556

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

/-- The Fourier transform of `g` agrees with `|2πξ|^s` times the Fourier transform of `f`
when paired against every Schwartz function. -/
def IsFractionalDerivative (s : ℝ) (f : Lp ℂ 1 (volume : Measure ℝ))
    {p : ℝ≥0∞} (g : Lp ℂ p (volume : Measure ℝ)) : Prop :=
  ∀ φ : 𝓢(ℝ, ℂ),
    (∫ x : ℝ, g x * (𝓕 φ) x) =
      ∫ ξ : ℝ, Complex.ofReal ((2 * Real.pi * |ξ|) ^ s) * (𝓕 (f : ℝ → ℂ)) ξ * φ ξ

theorem main :
    ∀ α β : ℝ, 0 < α → α ≤ β → ∃ C : ℝ, 0 < C ∧
      ∀ (f : Lp ℂ 1 (volume : Measure ℝ)) (gβ : Lp ℂ 2 (volume : Measure ℝ)),
        IsFractionalDerivative β f gβ →
          ∃ gα : Lp ℂ (ENNReal.ofReal (2 * β / (2 * β - α))) (volume : Measure ℝ),
            IsFractionalDerivative α f gα ∧
              ‖gα‖ ≤ C * ‖f‖ ^ (1 - α / β) * ‖gβ‖ ^ (α / β) := by
  sorry

end OMA.S_mo_179556

