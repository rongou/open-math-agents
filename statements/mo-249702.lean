import Mathlib

/-!
# Horizontal chord lengths of a simple plane curve

Source: https://mathoverflow.net/questions/249702
Credit: @marcusbuffett
-/

namespace OMA.S_mo_249702

open Set

/-- A simple continuous arc from (0,0) to (1,0) has a compact horizontal
chord set, and 0 is an accumulation point. These conclusions also apply
to piecewise smooth arcs with no horizontal tangent. -/
theorem main :
    ∀ (γ : ℝ → ℝ × ℝ), ContinuousOn γ (Icc 0 1) → InjOn γ (Icc 0 1) →
      γ 0 = (0, 0) → γ 1 = (1, 0) →
      let chords := {d : ℝ | 0 ≤ d ∧ ∃ s ∈ Icc (0 : ℝ) 1,
        ∃ t ∈ Icc (0 : ℝ) 1, γ t - γ s = (d, 0)}
      IsCompact chords ∧ 1 ∈ chords ∧ 0 ∈ closure (chords \ {0}) := by
  sorry

end OMA.S_mo_249702
