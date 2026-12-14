import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Fourier transform of second derivative turns differentiation into multiplication by -omega^2
Source: https://mathoverflow.net/questions/27114 (question body, opening example)

The question notes that on Euclidean space the Fourier transform converts the
differential equation `y'' = f` into the algebraic equation `-ω^2 ŷ(ω) = f̂(ω)`.

We formalize this 1D identity for any compactly supported `C^2` function
`y : ℝ → ℂ` and any real frequency `ω : ℝ`:
`∫ x : ℝ, deriv (deriv y) x * Complex.exp (-Complex.I * ω * x) = -(ω : ℂ) ^ 2 * ∫ x : ℝ, y x * Complex.exp (-Complex.I * ω * x)`.

Credit: @yhay81

Not stated: generalizations to manifolds, Lie groups, spherical harmonics, or
group algebras.
-/
namespace OMA.S_mo_27114

theorem main :
    ∀ (y : ℝ → ℂ), ContDiff ℝ 2 y → HasCompactSupport y →
      ∀ (ω : ℝ),
        ∫ x : ℝ, deriv (deriv y) x * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) =
          -((ω : ℂ) ^ 2) *
            ∫ x : ℝ, y x * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) := by
  sorry

end OMA.S_mo_27114
