import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# MathOverflow 510832: Canonical √x-normalization and logarithmic scaling in the explicit formula

For the Chebyshev explicit formula `ψ(x) - x ~ ∑_ρ x^ρ / ρ` with critical-line zeros
`ρ = 1/2 + i γ`, we formalize why the normalization `f(x) = (ψ(x) - x) / √x` together with
the logarithmic coordinate `u = log x` is the canonical stationarizing transformation:
1. **Exact `√x`-normalization and uniqueness of the exponent `α = 1/2`**:
   - For every `x > 0` and `γ : ℝ`, `x^(1/2 + i γ) / √x = exp(i γ log x)`.
   - Among all power normalizations `critMode α γ u = exp((1/2 - α) u + i γ u)`,
     `α = 1/2` is the unique exponent for which the mode has unit modulus (or is bounded) on `ℝ`.
2. **Canonical Haar-measure conversion (`dx/x = du`), Mellin-to-Fourier transform, and Euler
   dilation operator**:
   - Under `x = exp u`, `∫_{log a}^{log b} f(exp u) du = ∫_a^b f(x) / x dx` for continuous `f`.
   - Under `x = exp u`, the Fourier integral of `g(exp u) / √(exp u)` equals the critical-line
     Mellin integral `∫_a^b g(x) x^(-1/2 - i t) / x dx`.
   - Each critical-line mode `y ↦ exp(i γ log y)` is an eigenfunction of the Euler dilation
     operator `x d/dx` with purely imaginary eigenvalue `i γ`.
3. **Cesàro wide-sense stationarity and power spectrum of explicit-formula superpositions**:
   - For any finite set `S : Finset ℝ` of zero ordinates and any lag `τ : ℝ`, the Cesàro
     autocorrelation of `explicitSum S u = ∑_{γ ∈ S} exp(i γ u) / (1/2 + i γ)` converges as
     `T → +∞` to `∑_{γ ∈ S} exp(i γ τ) / (1/4 + γ²)`, depending only on the lag `τ`.
-/

namespace OMA.S_mo_510832

open MeasureTheory

/-- Critical-line mode `e^{-α u} (e^u)^{1/2 + i γ} = exp((1/2 - α) u + i γ u)` in `u = log x`. -/
noncomputable def critMode (α γ u : ℝ) : ℂ :=
  Complex.exp (((1 / 2 - α : ℝ) : ℂ) * (u : ℂ) + Complex.I * (γ : ℂ) * (u : ℂ))

/-- Finite explicit-formula superposition `∑_{γ ∈ S} exp(i γ u) / (1/2 + i γ)` in `u = log x`. -/
noncomputable def explicitSum (S : Finset ℝ) (u : ℝ) : ℂ :=
  ∑ γ ∈ S, Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)) / ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))

/-- Finite-window Cesàro autocorrelation `(2T)⁻¹ ∫_{-T}^T F(u + τ) conj(F(u)) du`. -/
noncomputable def autocorr (F : ℝ → ℂ) (T τ : ℝ) : ℂ :=
  ((2 * T : ℝ) : ℂ)⁻¹ * ∫ u in (-T)..T, F (u + τ) * starRingEnd ℂ (F u)

theorem main :
    ((∀ (x γ : ℝ), 0 < x →
        (x : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) / (Real.sqrt x : ℂ) =
          Complex.exp (Complex.I * (γ : ℂ) * (Real.log x : ℂ))) ∧
      (∀ (α γ : ℝ),
        ((∀ u : ℝ, ‖critMode α γ u‖ = 1) ↔ α = 1 / 2) ∧
        ((∃ M : ℝ, ∀ u : ℝ, ‖critMode α γ u‖ ≤ M) ↔ α = 1 / 2))) ∧
    ((∀ (f : ℝ → ℝ) (a b : ℝ), 0 < a → 0 < b → ContinuousOn f (Set.uIcc a b) →
        ∫ u in Real.log a..Real.log b, f (Real.exp u) = ∫ x in a..b, f x / x) ∧
      (∀ (g : ℝ → ℂ) (t a b : ℝ), 0 < a → 0 < b → ContinuousOn g (Set.uIcc a b) →
        ∫ u in Real.log a..Real.log b,
          g (Real.exp u) / (Real.sqrt (Real.exp u) : ℂ) *
            Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) =
        ∫ x in a..b,
          g x * (x : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) / (x : ℂ)) ∧
      (∀ (x γ : ℝ), 0 < x →
        HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (γ : ℂ) * (Real.log y : ℂ)))
          (Complex.I * (γ : ℂ) / (x : ℂ) *
            Complex.exp (Complex.I * (γ : ℂ) * (Real.log x : ℂ))) x)) ∧
    (∀ (S : Finset ℝ) (τ : ℝ),
      Filter.Tendsto (fun T : ℝ => autocorr (explicitSum S) T τ) Filter.atTop
        (nhds (∑ γ ∈ S, Complex.exp (Complex.I * (γ : ℂ) * (τ : ℂ)) /
          ((1 / 4 : ℂ) + (γ : ℂ) ^ 2)))) := by
  sorry

end OMA.S_mo_510832
