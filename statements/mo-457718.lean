import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trace-class property of oscillatory wave integrals vs divergence of real exponentials

Source: https://mathoverflow.net/questions/457718
Credit: @yhay81

The question asks, for a compact Riemannian manifold `(M, g)` with Laplacian
`Δ_g` and a test function `φ` supported in `(0, ∞)`:
1. Whether the oscillatory wave integral `T_φ = ∫_0^∞ e^{i t √Δ_g} φ(t) dt` is
   trace-class (`∑_k |∫ e^{i t √λ_k} φ(t) dt| < ∞`);
2. Whether the real-exponential variant `∫_0^∞ e^{t √Δ_g} φ(t) dt` converges /
   is trace-class.

This formalizes the complete spectral answer to both questions for test
functions supported on `[a, b]` (`0 < a < b`):
1. **Real-exponential variant fails (blows up):** for any nonnegative continuous
   `φ` on `[a, b]` with `∫_a^b φ > 0`,
   `Real.exp (a * √λ) * ∫_a^b φ ≤ ∫_a^b Real.exp (t * √λ) * φ(t) dt`,
   so the eigenvalues are unbounded as `λ → +∞` (hence not even bounded, let
   alone trace-class).
2. **Oscillatory wave variant is trace-class:** `m`-fold integration by parts
   for `φ : ℝ → ℂ` with `deriv^[r] φ` vanishing at `a` and `b` (`r < m`) gives
   `‖∫_a^b exp (i ω t) φ(t) dt‖ ≤ ω⁻¹ ^ m * ∫_a^b ‖deriv^[m] φ(t)‖ dt`
   for every `ω > 0`. Consequently, for any Weyl-type spectrum `ω : ℕ → ℝ`
   satisfying `c * k ≤ (ω k)^d` (`k ≥ 1`, `c > 0`, `d ≥ 1`), choosing `m = 2 * d`
   makes `k ↦ ‖∫_a^b exp (i ω_k t) φ(t) dt‖` summable (trace-class).
-/

open MeasureTheory

namespace OMA.S_mo_457718

theorem main :
    (∀ (a b : ℝ), 0 < a → a < b →
      ∀ (φ : ℝ → ℝ),
        ContinuousOn φ (Set.Icc a b) →
        (∀ t ∈ Set.Icc a b, 0 ≤ φ t) →
        0 < ∫ t in a..b, φ t →
        (∀ lam : ℝ, 0 ≤ lam →
          Real.exp (a * Real.sqrt lam) * ∫ t in a..b, φ t ≤
            ∫ t in a..b, Real.exp (t * Real.sqrt lam) * φ t) ∧
        (∀ M : ℝ, ∃ lam : ℝ, 0 ≤ lam ∧
          M < ∫ t in a..b, Real.exp (t * Real.sqrt lam) * φ t)) ∧
    (∀ (a b : ℝ), a < b →
      ∀ (m : ℕ) (φ : ℝ → ℂ),
        (∀ r : ℕ, r < m → ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (deriv^[r] φ) t) →
        (∀ r : ℕ, r ≤ m → ContinuousOn (deriv^[r] φ) (Set.Icc a b)) →
        (∀ r : ℕ, r < m → deriv^[r] φ a = 0 ∧ deriv^[r] φ b = 0) →
        (∀ ω : ℝ, 0 < ω →
          ‖∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * φ t‖ ≤
            ω⁻¹ ^ m * ∫ t in a..b, ‖deriv^[m] φ t‖) ∧
        (∀ (d : ℕ) (c : ℝ) (ω : ℕ → ℝ),
          m = 2 * d → 0 < c → (∀ k : ℕ, 1 ≤ k → 0 < ω k ∧ c * (k : ℝ) ≤ (ω k) ^ d) →
          Summable (fun k : ℕ =>
            ‖∫ t in a..b, Complex.exp (Complex.I * (ω k : ℂ) * (t : ℂ)) * φ t‖))) := by
  sorry

end OMA.S_mo_457718
