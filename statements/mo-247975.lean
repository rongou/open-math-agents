import Mathlib

/-!
# A question about Kolmogorov Superpositions

Source: https://mathoverflow.net/questions/247975
Credit: @thomasfredrickson

The post quotes Sprecher's remark that in a representation
`f(x₁, …, xₙ) = Φ(h₁(x₁) + ⋯ + hₙ(xₙ))` the outer function `Φ` must (in general) be
discontinuous, and the attribution to V. I. Arnold of the fact that even `f(x, y) = x y` cannot be
written as `Φ(h₁(x) + h₂(y))`, which the asker doubts (since `x y = exp(log x + log y)` for
`x, y > 0`). As clarified in the comments (VictorZurkowski), Arnold's claim is: `x y` on `[0,1]²`
cannot be represented as `Φ(h₁(x) + h₂(y))` with `Φ`, `h₁`, `h₂` continuous. This is the
statement formalized here (a known result attributed to Arnold; the asker asks why it holds).

Formalization notes:
* `h₁ h₂ : ℝ → ℝ` are only required to be continuous on `[0,1]`, and `Φ : ℝ → ℝ` only on the
  set of values `h₁ x + h₂ y` with `x, y ∈ [0,1]` (the weakest reading of continuous `Φ`).
* The identity is required for all `x, y ∈ [0,1]`.
-/

namespace OMA.S_mo_247975

open Set

theorem main :
    ¬ ∃ (Φ h₁ h₂ : ℝ → ℝ), ContinuousOn h₁ (Icc 0 1) ∧ ContinuousOn h₂ (Icc 0 1) ∧
      ContinuousOn Φ (image2 (fun x y => h₁ x + h₂ y) (Icc 0 1) (Icc 0 1)) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x * y = Φ (h₁ x + h₂ y) := by
  sorry

end OMA.S_mo_247975
