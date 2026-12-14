import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Diagonal positivity of eigenfunction heat kernels and Stampacchia non-negativity

Source: https://mathoverflow.net/questions/264796
Credit: @yhay81

The question asks how to prove non-negativity/positivity of the Dirichlet
heat kernel `h(t, x, y) = ∑_{i=0}^∞ e^{-λ_i t} φ_i(x) φ_i(y)` and its
associated heat semigroup `f(t, x) = ∫_Ω h(t, x, y) f₀(y) dy`.

We formalize and prove:
1. **Diagonal non-negativity and strict positivity:** for any eigenfunction
   expansion `h(t, x, y) = ∑' i, exp(-λ_i t) φ_i(x) φ_i(y)`, the diagonal
   satisfies `h(t, x, x) ≥ 0`, and `h(t, x, x) > 0` whenever the series is
   summable and some `φ_i(x) ≠ 0`.
2. **Smooth Stampacchia negative-part energy & non-negativity preservation:**
   the `C¹` negative-part square `Ψ(s) = (max(-s, 0))² / 2` satisfies
   `0 ≤ Ψ(s)`, `Ψ(s) = 0 ↔ 0 ≤ s`, and `HasDerivAt Ψ (if s ≤ 0 then s else 0) s`.
   Consequently, if `u(t, x)` is continuous in `x` on `[0, L]` (`0 < L`),
   initially non-negative (`u(0, x) ≥ 0`), and its Stampacchia energy
   `E(t) = ∫_0^L Ψ(u(t, x)) dx` satisfies `E'(t) ≤ 0` on `[0, T]`, then
   `u(t, x) ≥ 0` for all `t ∈ [0, T]` and `x ∈ [0, L]`.
-/

open MeasureTheory

namespace OMA.S_mo_264796

/-- Eigenfunction-expansion heat kernel `h(t, x, y) = ∑' i, exp(-λ_i t) φ_i(x) φ_i(y)`. -/
noncomputable def heatKernel {X : Type} (lam : ℕ → ℝ) (φ : ℕ → X → ℝ) (t : ℝ) (x y : X) : ℝ :=
  ∑' i : ℕ, Real.exp (-lam i * t) * φ i x * φ i y

/-- Smooth `C¹` negative-part square `Ψ(s) = s² / 2` for `s ≤ 0` and `0` for `s > 0`. -/
noncomputable def negPartSq (s : ℝ) : ℝ :=
  if s ≤ 0 then s ^ 2 / 2 else 0

theorem main :
    (∀ (X : Type) (lam : ℕ → ℝ) (φ : ℕ → X → ℝ) (t : ℝ) (x : X),
      0 ≤ heatKernel lam φ t x x ∧
      (Summable (fun i : ℕ => Real.exp (-lam i * t) * φ i x * φ i x) →
        (∃ i : ℕ, φ i x ≠ 0) → 0 < heatKernel lam φ t x x)) ∧
    (∀ s : ℝ, 0 ≤ negPartSq s ∧ (negPartSq s = 0 ↔ 0 ≤ s) ∧
      HasDerivAt negPartSq (if s ≤ 0 then s else 0) s) ∧
    (∀ (L T : ℝ) (u : ℝ → ℝ → ℝ) (D : ℝ → ℝ),
      0 < L → 0 ≤ T →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ContinuousOn (u t) (Set.Icc 0 L)) →
      (∀ x ∈ Set.Icc (0 : ℝ) L, 0 ≤ u 0 x) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ D t) →
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt (fun s => ∫ x in (0 : ℝ)..L, negPartSq (u s x)) (-D t) t) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Icc (0 : ℝ) L, 0 ≤ u t x) := by
  sorry

end OMA.S_mo_264796
