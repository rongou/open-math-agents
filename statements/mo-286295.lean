import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Limiting behavior of the integrated sign of small Brownian increments

Source: https://mathoverflow.net/questions/286295
Credit: @yhay81

The question asks for the limiting behavior as `ε → 0⁺` of
`X_t^ε = ∫_0^t sign(Y_{s+ε} - Y_s) ds` for a Gaussian process `Y` (such as fractional
Brownian motion) and proposes decomposing
`sign(u) = 1_{u > 0} - 1_{u < 0} = 1_{u = 0} - 2 · 1_{u < 0}`.

We prove:
1. The proposed sign identity fails (e.g. at `u = 1`), and the corrected identity is
   `sign(u) = 1 - 1_{u = 0} - 2 · 1_{u < 0}` for all `u : ℝ`.
2. In the standard Brownian motion case (`H = 1/2`), disjoint increments are independent
   and symmetric so the covariance kernel `C ε s u = E[sign(B_{s+ε}-B_s) sign(B_{u+ε}-B_u)]`
   satisfies `C ε s u ≤ 1` and `C ε s u = 0` for `|s - u| ≥ ε`. For any `t ≥ 0` and `ε > 0`,
   the resulting second-moment integral satisfies
   `∫ s in Set.Icc 0 t, ∫ u in Set.Icc 0 t, C ε s u ≤ 2 * ε * t`,
   which tends to `0` as `ε → 0⁺` (giving `X_t^ε → 0` in `L²` and in distribution).
-/

namespace OMA.S_mo_286295

open MeasureTheory Filter

/-- Correction of the proposed sign decomposition and the `L²` upper bound
`∫_0^t ∫_0^t C(ε, s, u) du ds ≤ 2 ε t → 0` for the integrated sign of small
Brownian increments. -/
theorem main :
    (¬ ∀ u : ℝ,
      ((if 0 < u then (1 : ℝ) else 0) - (if u < 0 then 1 else 0)) =
        (if u = 0 then 1 else 0) - 2 * (if u < 0 then 1 else 0)) ∧
    (∀ u : ℝ,
      ((if 0 < u then (1 : ℝ) else 0) - (if u < 0 then 1 else 0)) =
        1 - (if u = 0 then 1 else 0) - 2 * (if u < 0 then 1 else 0)) ∧
    (∀ (t : ℝ) (C : ℝ → ℝ → ℝ → ℝ),
      0 ≤ t →
      (∀ ε > 0, ∀ s ∈ Set.Icc 0 t, IntegrableOn (fun u => C ε s u) (Set.Icc 0 t)) →
      (∀ ε > 0, IntegrableOn (fun s => ∫ u in Set.Icc 0 t, C ε s u) (Set.Icc 0 t)) →
      (∀ ε > 0, ∀ s u, C ε s u ≤ 1) →
      (∀ ε > 0, ∀ s u, ε ≤ |s - u| → C ε s u = 0) →
      (∀ ε > 0, ∫ s in Set.Icc 0 t, ∫ u in Set.Icc 0 t, C ε s u ≤ 2 * ε * t) ∧
      ((∀ ε > 0, 0 ≤ ∫ s in Set.Icc 0 t, ∫ u in Set.Icc 0 t, C ε s u) →
        Tendsto (fun ε => ∫ s in Set.Icc 0 t, ∫ u in Set.Icc 0 t, C ε s u)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))) := by
  sorry

end OMA.S_mo_286295
