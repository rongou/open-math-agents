import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Pathwise uniqueness of jump-SDEs under local Lipschitz condition via localization and Grönwall

Source: https://mathoverflow.net/questions/492260
Credit: @yhay81

The question asks whether pathwise uniqueness holds for a Poisson-driven jump-SDE
`dX_t = b(X_{t-}) dt + ∫_{|z|<1} a(X_{t-}, z) Ñ(dt, dz)` under a local Lipschitz condition
`|b(x) - b(y)|^2 + ∫_{|z|<1} |a(x, z) - a(y, z)|^2 ν(dz) ≤ L(R) |x - y|^2` on `|x|, |y| ≤ R`,
asking whether the stopping-time localization argument from Brownian SDEs carries over.

We formalize the two core analytical pillars of the localization-Grönwall uniqueness proof:
1. **Grönwall uniqueness lemma:** For any `T ≥ 0`, `C ≥ 0`, and function `u : ℝ → ℝ`
   continuous on `[0, T]` with `0 ≤ u t` and `u t ≤ C * ∫ s in 0..t, u s` for all
   `t ∈ [0, T]`, we have `u t = 0` for all `t ∈ [0, T]`.
2. **Stopping-time localization to global pathwise uniqueness:**
   - For any two paths `X, Y : ℝ → E` and stopping times `τ : ℕ → ℝ` with `τ R → +∞`,
     if the stopped paths agree for every `R` (`∀ R t, 0 ≤ t → X (min t (τ R)) = Y (min t (τ R))`),
     then `X t = Y t` for all `t ≥ 0`.
   - Combined on a measure space `(Ω, μ)`: if for each `R : ℕ`, the localized `L^2` error
     `u_R(t) = ∫ ω, dist (X ω (min t (τ R ω))) (Y ω (min t (τ R ω))) ^ 2 ∂μ` is continuous
     on `[0, T]` and satisfies `u_R(t) ≤ L(R) * ∫ s in 0..t, u_R(s)` (from the local
     Lipschitz bound and Itô–Lévy isometry), then `u_R(t) = 0` for all `R` and `t ∈ [0, T]`.
-/

namespace OMA.S_mo_492260

open MeasureTheory Filter

theorem main :
    (∀ (T C : ℝ) (u : ℝ → ℝ),
      0 ≤ T → 0 ≤ C →
      ContinuousOn u (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ u t) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, u t ≤ C * ∫ s in (0 : ℝ)..t, u s) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, u t = 0) ∧
    (∀ (E : Type) (X Y : ℝ → E) (τ : ℕ → ℝ),
      Tendsto τ atTop atTop →
      (∀ R : ℕ, ∀ t : ℝ, 0 ≤ t → X (min t (τ R)) = Y (min t (τ R))) →
      ∀ t : ℝ, 0 ≤ t → X t = Y t) ∧
    (∀ (Ω E : Type) [MeasurableSpace Ω] [PseudoMetricSpace E] (μ : Measure Ω)
      (T : ℝ) (L : ℕ → ℝ) (X Y : Ω → ℝ → E) (τ : ℕ → Ω → ℝ),
      0 ≤ T →
      (∀ R : ℕ, 0 ≤ L R) →
      (∀ R : ℕ, ContinuousOn
        (fun t => ∫ ω, dist (X ω (min t (τ R ω))) (Y ω (min t (τ R ω))) ^ 2 ∂μ) (Set.Icc 0 T)) →
      (∀ R : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        (∫ ω, dist (X ω (min t (τ R ω))) (Y ω (min t (τ R ω))) ^ 2 ∂μ) ≤
          L R * ∫ s in (0 : ℝ)..t,
            ∫ ω, dist (X ω (min s (τ R ω))) (Y ω (min s (τ R ω))) ^ 2 ∂μ) →
      ∀ R : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        (∫ ω, dist (X ω (min t (τ R ω))) (Y ω (min t (τ R ω))) ^ 2 ∂μ) = 0) := by
  sorry

end OMA.S_mo_492260
