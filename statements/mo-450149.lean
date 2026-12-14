import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Multiplicative invariance of the Haar measure `|x|⁻¹ dx` on `ℝˣ`

Source: https://mathoverflow.net/questions/450149 (question body).
The question recalls Alain Connes's remark that for a local field `K`, the additive Haar
measure `dx` on `(K, +)` and the multiplicative Haar measure `d*x` on `K*` are related by
`dx = |x| d*x`. For the Archimedean local field `K = ℝ`, we formalize the multiplicative
invariance of `|x|⁻¹ dx`: for every `a : ℝ` with `a ≠ 0` and every function `f : ℝ → ℝ`,
`∫ x : ℝ, f (a * x) * |x|⁻¹ = ∫ x : ℝ, f x * |x|⁻¹`.
Credit: @yhay81

Not stated here: the main question concerning Connes's global-field formula
`dx = lim_{ε → 0} ε |x|^{1 + ε} d*x`.
-/

namespace OMA.S_mo_450149

open MeasureTheory

theorem main :
    ∀ (a : ℝ), a ≠ 0 → ∀ (f : ℝ → ℝ),
      ∫ x : ℝ, f (a * x) * |x|⁻¹ = ∫ x : ℝ, f x * |x|⁻¹ := by
  sorry

end OMA.S_mo_450149
