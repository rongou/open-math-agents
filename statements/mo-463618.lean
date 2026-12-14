import Mathlib

/-!
# MathOverflow 463618: Beyond Watson's lemma

Source: https://mathoverflow.net/questions/463618
Question by: SnowRabbit

Asks whether for every smooth function `f : ℝ → ℂ` (on `[0, 1]`), there exist a smooth
function `a : ℝ → ℂ` and `ε > 0` such that as `x → 0⁺`,
`f(x) = (1 / x) * ∫_0^1 exp(-s / x) * a(s) ds + O(exp(-ε / x))`.
-/

namespace OMA.S_mo_463618

theorem main :
    ∀ f : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f →
      ∃ (a : ℝ → ℂ) (ε : ℝ), ContDiff ℝ (⊤ : ℕ∞) a ∧ 0 < ε ∧
        ∃ C > 0, ∃ δ > 0, ∀ x : ℝ, 0 < x → x < δ →
          ‖f x - (x : ℂ)⁻¹ *
            intervalIntegral (fun s : ℝ => Complex.exp (-((s / x : ℝ) : ℂ)) * a s)
              0 1 MeasureTheory.volume‖ ≤ C * Real.exp (-ε / x) := by
  sorry

end OMA.S_mo_463618
