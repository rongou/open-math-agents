import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Poisson-solve-free 1D H⁻¹ norm of a zero-mean function on [a, b]

Source: https://mathoverflow.net/questions/63377
Credit: @yhay81

The question asks for ways to compute or approximate the `H⁻¹` norm of a
zero-mean function on a compact non-periodic domain without performing a
Poisson solve (`-Δv = f`, `‖f‖_{H⁻¹} = ‖∇v‖_{L²}`).

In the 1D non-periodic domain `[a, b]` (`a ≤ b`), for any continuous zero-mean
function `f` (`∫_a^b f = 0`), the cumulative integral `F(x) = ∫_a^x f(t) dt`
vanishes at both endpoints (`F(a) = F(b) = 0`) and satisfies:
1. Integration by parts: `∫_a^b f φ = -∫_a^b F φ'` for every `C¹` test
   function `φ` on `[a, b]`;
2. Sharp duality bound: `(∫_a^b f φ)² ≤ (∫_a^b F²)(∫_a^b (φ')²)`;
3. Exact attainment: for `φ(x) = -∫_a^x F(t) dt` (which also solves the
   Neumann Poisson problem `-φ'' = f`, `φ'(a) = φ'(b) = 0`),
   `∫_a^b f φ = ∫_a^b F² = ∫_a^b (φ')²`, showing `‖f‖_{H⁻¹_N(a, b)} = ‖F‖_{L²(a, b)}`
   directly by quadrature without a Poisson solve.
-/

open MeasureTheory

namespace OMA.S_mo_63377

/-- Cumulative integral `F(x) = ∫_a^x f(t) dt`. -/
noncomputable def antideriv (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in a..x, f t

theorem main :
    ∀ (a b : ℝ), a ≤ b →
      ∀ (f : ℝ → ℝ), Continuous f → (∫ t in a..b, f t) = 0 →
        antideriv a f a = 0 ∧
        antideriv a f b = 0 ∧
        (∀ (φ : ℝ → ℝ),
          (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ φ x) →
          ContinuousOn φ (Set.Icc a b) →
          ContinuousOn (deriv φ) (Set.Icc a b) →
          (∫ x in a..b, f x * φ x) = -(∫ x in a..b, antideriv a f x * deriv φ x) ∧
          (∫ x in a..b, f x * φ x) ^ 2 ≤
            (∫ x in a..b, (antideriv a f x) ^ 2) * (∫ x in a..b, (deriv φ x) ^ 2)) ∧
        (∃ (φ : ℝ → ℝ),
          (∀ x : ℝ, HasDerivAt φ (-antideriv a f x) x) ∧
          deriv φ a = 0 ∧ deriv φ b = 0 ∧
          (∫ x in a..b, f x * φ x) = ∫ x in a..b, (antideriv a f x) ^ 2 ∧
          (∫ x in a..b, (deriv φ x) ^ 2) = ∫ x in a..b, (antideriv a f x) ^ 2) := by
  sorry

end OMA.S_mo_63377
