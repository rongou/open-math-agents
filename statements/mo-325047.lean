import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Domain of the generator of a Bessel process

Source: https://mathoverflow.net/questions/325047
Credit: @yhay81

For the Bessel process generator
`L f(r) = (1 / 2) f''(r) + ((1 + 2 ν) / (2 r)) f'(r)` on `r > 0`,
the question asks where the reflecting boundary condition at `r → 0⁺` comes from
(the question writes `r^{1 - 2ν} f'(r) → 0`, whereas for the displayed generator
with `(1 + 2ν) / (2r)` the exact Feller scale derivative is proportional to `r^{1 + 2ν} f'(r)`).

We formalize Feller's Sturm–Liouville / scale-and-speed derivation on `(0, ∞)`:
1. Sturm–Liouville identity: `(d/dr)(r^{1 + 2ν} f'(r)) = 2 r^{1 + 2ν} L f(r)` for all `r > 0`.
2. Scale function `s(r) = r^{-2ν}`: `L s(r) = 0` for all `r > 0`, and its scale derivative
   satisfies `r^{1 + 2ν} f'(r) = (-2ν) · (f'(r) / s'(r))` when `ν ≠ 0`.
3. Speed-measure integration by parts on `[ε, R]` (`0 < ε ≤ R`):
   `∫_ε^R (L f(r)) g(r) · (2 r^{1 + 2ν}) dr = R^{1 + 2ν} f'(R) g(R) - ε^{1 + 2ν} f'(ε) g(ε) - ∫_ε^R r^{1 + 2ν} f'(r) g'(r) dr`,
   exhibiting the boundary flux term `ε^{1 + 2ν} f'(ε) g(ε)` whose vanishing as `ε → 0⁺`
   yields the reflecting boundary condition `lim_{r → 0⁺} r^{1 + 2ν} f'(r) = 0`.
-/

namespace OMA.S_mo_325047

open Set

theorem main :
    ∀ (ν : ℝ),
      (∀ (f' f'' : ℝ → ℝ) (r : ℝ), 0 < r →
        HasDerivAt f' (f'' r) r →
        HasDerivAt (fun t : ℝ => t ^ (1 + 2 * ν) * f' t)
          (2 * r ^ (1 + 2 * ν) * ((1 / 2 : ℝ) * f'' r + (1 + 2 * ν) / (2 * r) * f' r)) r) ∧
      (∀ r : ℝ, 0 < r →
        HasDerivAt (fun t : ℝ => t ^ (-2 * ν)) (-2 * ν * r ^ (-2 * ν - 1)) r ∧
        HasDerivAt (fun t : ℝ => -2 * ν * t ^ (-2 * ν - 1))
          (-2 * ν * (-2 * ν - 1) * r ^ (-2 * ν - 2)) r ∧
        (1 / 2 : ℝ) * (-2 * ν * (-2 * ν - 1) * r ^ (-2 * ν - 2)) +
          (1 + 2 * ν) / (2 * r) * (-2 * ν * r ^ (-2 * ν - 1)) = 0) ∧
      (∀ (ε R : ℝ) (f' f'' g g' : ℝ → ℝ),
        0 < ε → ε ≤ R →
        ContinuousOn f' (Icc ε R) →
        ContinuousOn f'' (Icc ε R) →
        ContinuousOn g (Icc ε R) →
        ContinuousOn g' (Icc ε R) →
        (∀ r ∈ Ioo ε R, HasDerivAt f' (f'' r) r) →
        (∀ r ∈ Ioo ε R, HasDerivAt g (g' r) r) →
        (∫ r in ε..R, ((1 / 2 : ℝ) * f'' r + (1 + 2 * ν) / (2 * r) * f' r) *
            g r * (2 * r ^ (1 + 2 * ν))) =
          (R ^ (1 + 2 * ν) * f' R * g R - ε ^ (1 + 2 * ν) * f' ε * g ε) -
            ∫ r in ε..R, r ^ (1 + 2 * ν) * f' r * g' r) := by
  sorry

end OMA.S_mo_325047
