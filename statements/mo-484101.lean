import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Uniqueness of the Wiener martingale problem via the characteristic-function ODE (no Itô's lemma)

Source: https://mathoverflow.net/questions/484101

The asker asks how to show that the Wiener measure is the unique solution to the martingale
problem `M_t^f = f(W_t) - f(W_0) - (1/2) ∫_0^t f''(W_r) dr` without using Itô's lemma.

Testing the martingale relation on the bounded smooth functions `f_ξ(x) = exp(i ξ x)` (whose
second derivative is `f_ξ''(x) = -ξ² f_ξ(x)`) against any `F_s`-measurable bounded cylinder
functional `G` gives the integral equation
`φ(t) - φ(s) = -(ξ² / 2) ∫_s^t φ(r) dr`
for the characteristic function `φ(t) = E[exp(i ξ W_t) G]`.

This statement formalizes both steps of the uniqueness proof:
1. Uniqueness of the complex characteristic-function integral equation: any continuous
   `φ : ℝ → ℂ` satisfying `φ(t) - φ(s) = -(ξ² / 2) ∫_s^t φ(r) dr` for all `t ≥ s` is uniquely
   given by `φ(t) = φ(s) * exp(-(ξ² / 2)(t - s))` for all `t ≥ s`.
2. Induction over time increments `0 = t_0 ≤ t_1 ≤ ... ≤ t_m`: iterating the one-step conditional
   Gaussian characteristic factor uniquely determines all finite-dimensional characteristic
   functions `∏_k exp(-(ξ_k² / 2)(t_{k+1} - t_k))`.

Credit: @yhay81

Not stated: approximation of `exp(i ξ x)` by compactly supported `C²` test functions or the
π-λ theorem extending uniqueness from finite-dimensional cylinder sets to `B(C([0, T]; ℝ))`.
-/

namespace OMA.S_mo_484101

theorem main :
    (∀ (ξ s : ℝ) (φ : ℝ → ℂ),
      Continuous φ →
      (∀ t : ℝ, s ≤ t → φ t - φ s = -((ξ ^ 2 / 2 : ℝ) : ℂ) * ∫ r in s..t, φ r) →
      ∀ t : ℝ, s ≤ t →
        φ t = φ s * Complex.exp (-((ξ ^ 2 / 2 * (t - s) : ℝ) : ℂ))) ∧
    (∀ (m : ℕ) (times : Fin (m + 1) → ℝ) (ξ : Fin m → ℝ) (Φ : Fin (m + 1) → ℂ),
      Φ 0 = 1 →
      (∀ k : Fin m,
        Φ k.succ = Φ k.castSucc *
          Complex.exp (-((ξ k ^ 2 / 2 * (times k.succ - times k.castSucc) : ℝ) : ℂ))) →
      Φ (Fin.last m) =
        ∏ k : Fin m,
          Complex.exp (-((ξ k ^ 2 / 2 * (times k.succ - times k.castSucc) : ℝ) : ℂ))) := by
  sorry

end OMA.S_mo_484101
