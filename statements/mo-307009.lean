import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Equality cases and regularity for Nash and Poincare inequalities (mo-307009)

Formalization of the equality cases and regularity for the 1D Poincare and
Nash inequalities:
1. Sharp Dirichlet Poincare (Wirtinger) inequality on `[0, L]` (`L > 0`) for
   `u ∈ C¹([0, L])` with `u(0) = u(L) = 0`, together with the complete
   characterization of equality: equality holds if and only if
   `u(x) = c * sin(π x / L)` on `[0, L]` for some `c : ℝ`.
2. Global 1D Nash inequality on `ℝ` for `u ∈ C¹(ℝ) ∩ L¹(ℝ) ∩ H¹(ℝ)` vanishing at `±∞`:
   `(∫ u²)^3 ≤ (∫ (u')²) * (∫ |u|)^4`.
3. Carlen-Loss 1D Nash extremal family `c * (1 + cos(π(x - x₀)/R))` supported on
   `[x₀ - R, x₀ + R]`: exact `C¹(ℝ)` regularity with vanishing derivative at the
   free boundary `x₀ ± R`, non-differentiability of `u'` at `x₀ + R` (hence
   `C^{1,1}(ℝ) \ C²(ℝ)`), exact Euler-Lagrange equation on `(x₀ - R, x₀ + R)`,
   and exact sharp Carlen-Loss Nash constant `27 / (16 * π²)`.
-/

namespace OMA.S_mo_307009

noncomputable def carlenLossExtremal (c R x₀ x : ℝ) : ℝ :=
  if |x - x₀| ≤ R then c * (1 + Real.cos (Real.pi * (x - x₀) / R)) else 0

theorem main :
    (∀ (L : ℝ) (u u' : ℝ → ℝ),
      0 < L →
      (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt u (u' x) x) →
      ContinuousOn u' (Set.Icc (0 : ℝ) L) →
      u 0 = 0 →
      u L = 0 →
      (Real.pi / L) ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2 ≤ ∫ x in (0 : ℝ)..L, u' x ^ 2 ∧
      ((Real.pi / L) ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2 = ∫ x in (0 : ℝ)..L, u' x ^ 2 ↔
        ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) L, u x = c * Real.sin (Real.pi * x / L))) ∧
    (∀ (u u' : ℝ → ℝ),
      (∀ x : ℝ, HasDerivAt u (u' x) x) →
      Continuous u' →
      Filter.Tendsto u Filter.atTop (nhds 0) →
      Filter.Tendsto u Filter.atBot (nhds 0) →
      MeasureTheory.Integrable u →
      MeasureTheory.Integrable (fun x : ℝ => u x ^ 2) →
      MeasureTheory.Integrable (fun x : ℝ => u' x ^ 2) →
      (∫ x : ℝ, u x ^ 2) ^ 3 ≤ (∫ x : ℝ, u' x ^ 2) * (∫ x : ℝ, |u x|) ^ 4) ∧
    (∀ (c R x₀ : ℝ),
      0 < c →
      0 < R →
      ∃ u' : ℝ → ℝ,
        (∀ x : ℝ, HasDerivAt (carlenLossExtremal c R x₀) (u' x) x) ∧
        Continuous u' ∧
        u' (x₀ - R) = 0 ∧
        u' (x₀ + R) = 0 ∧
        ¬ DifferentiableAt ℝ u' (x₀ + R) ∧
        (∀ x ∈ Set.Ioo (x₀ - R) (x₀ + R),
          HasDerivAt u' (-c * (Real.pi / R) ^ 2 * Real.cos (Real.pi * (x - x₀) / R)) x) ∧
        MeasureTheory.Integrable (carlenLossExtremal c R x₀) ∧
        MeasureTheory.Integrable (fun x : ℝ => carlenLossExtremal c R x₀ x ^ 2) ∧
        MeasureTheory.Integrable (fun x : ℝ => u' x ^ 2) ∧
        (∫ x : ℝ, carlenLossExtremal c R x₀ x ^ 2) ^ 3 =
          (27 / (16 * Real.pi ^ 2)) *
            (∫ x : ℝ, u' x ^ 2) * (∫ x : ℝ, |carlenLossExtremal c R x₀ x|) ^ 4) := by
  sorry

end OMA.S_mo_307009
