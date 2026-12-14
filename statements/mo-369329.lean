import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Absolute convergence, 1-periodicity, and continuity of Schwartz function periodization

Source: https://mathoverflow.net/questions/369329 (question body)

The question defines the periodization operator on Schwartz functions `φ ∈ S(ℝ)` by
`Per(φ)(x) = ∑' n : ℤ, φ(x - n)` and notes that due to the rapid decay of `φ`, the sum
converges pointwise and defines a continuous (in fact smooth) 1-periodic function on `ℝ`.

We formalize this for every Schwartz function `φ : SchwartzMap ℝ ℂ`:
1. For every `x : ℝ`, the series `n ↦ φ (x - n)` is absolutely summable
   (`Summable (fun n : ℤ => ‖φ (x - (n : ℝ))‖)`).
2. `periodize φ` is 1-periodic (`∀ x : ℝ, periodize φ (x + 1) = periodize φ x`).
3. `periodize φ : ℝ → ℂ` is continuous.

Conventions: `SchwartzMap ℝ ℂ` is Mathlib's Schwartz space `S(ℝ, ℂ)` and `∑'` is `tsum`.

Credit: @yhay81

Not stated: higher derivatives (`C^∞` smoothness), the space of rapidly decaying
distributions `O'_C(ℝ)`, periodic distributions `S'(𝕋)`, and maximal extensions of `Per`.
-/

namespace OMA.S_mo_369329

/-- The periodization operator `Per(φ)(x) = ∑_{n ∈ ℤ} φ(x - n)` on `S(ℝ, ℂ)`. -/
noncomputable def periodize (φ : SchwartzMap ℝ ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, φ (x - (n : ℝ))

theorem main :
    ∀ φ : SchwartzMap ℝ ℂ,
      (∀ x : ℝ, Summable (fun n : ℤ => ‖φ (x - (n : ℝ))‖)) ∧
      (∀ x : ℝ, periodize φ (x + 1) = periodize φ x) ∧
      Continuous (periodize φ) := by
  sorry

end OMA.S_mo_369329
