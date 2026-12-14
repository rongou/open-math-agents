import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Fourier transform of Green function and its derivative

Source: https://mathoverflow.net/questions/359527
Credit: @yhay81

For a Sturm-Liouville Green function on `[0, b]` of the form
`G_b(x, y) = φ(x) χ(y)` for `x ≤ y` and `G_b(x, y) = χ(x) φ(y)` for `x > y`,
the integral operator `(G_b h)(x) = χ(x) ∫_0^x φ(y) h(y) dy + φ(x) ∫_x^b χ(y) h(y) dy`
is continuous across the diagonal `y = x`. Consequently:
1. Differentiating with respect to `x`, the two Leibniz diagonal boundary terms
   `χ(x) φ(x) h(x)` and `-φ(x) χ(x) h(x)` cancel identically, yielding
   `(d/dx) ∫_0^b G_b(x, y) h(y) dy = χ'(x) ∫_0^x φ(y) h(y) dy + φ'(x) ∫_x^b χ(y) h(y) dy`
   (i.e. differentiation under the integral sign `∫_0^b (∂_x G_b)(x, y) h(y) dy`).
2. In particular, if `(G_b h)(x) = u(x) / (z - λ)` for all `x`, then
   `∫_0^b (∂_x G_b)(x, y) h(y) dy = u'(x) / (z - λ)` (justifying the Levitan & Sargsjan
   p. 57 identity for the Fourier transform of `∂_x G`).
-/

open MeasureTheory

namespace OMA.S_mo_359527

/-- Integral `∫_0^b G_b(x, y) h(y) dy` of a Sturm-Liouville Green kernel
`G_b(x, y) = φ(x) χ(y)` (`x ≤ y`), `χ(x) φ(y)` (`x > y`). -/
noncomputable def greenIntegral (φ χ h : ℝ → ℝ) (b x : ℝ) : ℝ :=
  χ x * (∫ y in (0 : ℝ)..x, φ y * h y) + φ x * (∫ y in x..b, χ y * h y)

/-- Integral `∫_0^b (∂_x G_b)(x, y) h(y) dy` of the `x`-derivative of the Green kernel. -/
noncomputable def greenDerivIntegral (φ χ h : ℝ → ℝ) (b x : ℝ) : ℝ :=
  deriv χ x * (∫ y in (0 : ℝ)..x, φ y * h y) + deriv φ x * (∫ y in x..b, χ y * h y)

/-- Differentiation under the integral sign for the Sturm-Liouville Green kernel and
its consequence for the Fourier transform of `∂_x G_b`. -/
theorem main :
    (∀ (φ χ h : ℝ → ℝ) (b x : ℝ),
      Differentiable ℝ φ →
      Differentiable ℝ χ →
      Continuous h →
      HasDerivAt (greenIntegral φ χ h b) (greenDerivIntegral φ χ h b x) x) ∧
    (∀ (φ χ h u : ℝ → ℝ) (b z lam : ℝ),
      Differentiable ℝ φ →
      Differentiable ℝ χ →
      Continuous h →
      Differentiable ℝ u →
      (∀ x : ℝ, greenIntegral φ χ h b x = u x / (z - lam)) →
      ∀ x : ℝ, greenDerivIntegral φ χ h b x = deriv u x / (z - lam)) := by
  sorry

end OMA.S_mo_359527
