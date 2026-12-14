import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `L^2`–`L^∞` interpolation of 3D Hartree time decay into `L^3` and `L^2_t([1, ∞); L^4_x)`

Source: https://mathoverflow.net/questions/163874
Credit: @yhay81

For the 3D Hartree equation with Coulomb potential, Hayashi and Naumkin proved the sharp
dispersive decay `‖φ(t)‖_{L^∞} ≤ C t^{-3/2}` alongside `L^2` mass conservation
`‖φ(t)‖_{L^2} ≤ M`. Interpolating `L^2` and `L^∞` yields:
1. **General `L^2`–`L^∞` interpolation:** for any `p ≥ 2`, `B ≥ 0`, and measurable
   `f : X → ℝ` with `|f x| ≤ B` and `|f|^2` integrable on `(X, μ)`,
   `(∫ x, |f x| ^ p ∂μ) ^ (1 / p) ≤ ((∫ x, |f x| ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ (2 / p) * B ^ (1 - 2 / p)`.
2. **Resulting `L^3` and `L^4` decay rates and `L^2_t([1, ∞); L^4_x)` integrability:**
   for `M ≥ 0`, `C ≥ 0`, and `t ≥ 1`:
   - `M ^ (2 / 3 : ℝ) * (C * t ^ (-(3 / 2 : ℝ))) ^ (1 - 2 / 3 : ℝ) = M ^ (2 / 3 : ℝ) * C ^ (1 / 3 : ℝ) * t ^ (-(1 / 2 : ℝ))`,
   - `M ^ (2 / 4 : ℝ) * (C * t ^ (-(3 / 2 : ℝ))) ^ (1 - 2 / 4 : ℝ) = M ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) * t ^ (-(3 / 4 : ℝ))`,
   - and `∫ t in (1 : ℝ)..R, (t ^ (-(3 / 4 : ℝ))) ^ 2 = 2 - 2 * R ^ (-(1 / 2 : ℝ))` for all
     `R ≥ 1`, which tends to `2 < ∞` as `R → ∞`.
-/

namespace OMA.S_mo_163874

/-- `L^2`–`L^∞` interpolation inequality on a measure space, the resulting `t^{-1/2}` (`L^3`)
and `t^{-3/4}` (`L^4`) decay exponents for the 3D Hartree equation, and `L^2_t([1, ∞))`
integrability of `t^{-3/4}`. -/
theorem main :
    (∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
      (f : X → ℝ) (p B : ℝ),
      2 ≤ p →
      0 ≤ B →
      (∀ x, |f x| ≤ B) →
      MeasureTheory.Integrable (fun x => |f x| ^ 2) μ →
      MeasureTheory.Integrable (fun x => |f x| ^ p) μ →
      (∫ x, |f x| ^ p ∂μ) ^ (1 / p) ≤
        ((∫ x, |f x| ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ (2 / p) * B ^ (1 - 2 / p)) ∧
    (∀ (M C t : ℝ), 0 ≤ M → 0 ≤ C → 1 ≤ t →
      M ^ (2 / 3 : ℝ) * (C * t ^ (-(3 / 2 : ℝ))) ^ (1 - 2 / 3 : ℝ) =
        M ^ (2 / 3 : ℝ) * C ^ (1 / 3 : ℝ) * t ^ (-(1 / 2 : ℝ)) ∧
      M ^ (2 / 4 : ℝ) * (C * t ^ (-(3 / 2 : ℝ))) ^ (1 - 2 / 4 : ℝ) =
        M ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) * t ^ (-(3 / 4 : ℝ))) ∧
    ((∀ R : ℝ, 1 ≤ R →
        ∫ t in (1 : ℝ)..R, (t ^ (-(3 / 4 : ℝ))) ^ 2 = 2 - 2 * R ^ (-(1 / 2 : ℝ))) ∧
      Filter.Tendsto (fun R : ℝ => ∫ t in (1 : ℝ)..R, (t ^ (-(3 / 4 : ℝ))) ^ 2)
        Filter.atTop (nhds 2)) := by
  sorry

end OMA.S_mo_163874
