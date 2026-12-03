import Mathlib

namespace OMA.S_mo_81728

/-- For two tasks of equal period, fixing one phase at zero, the other phase
    overlaps it exactly in these two intervals when 0 ≤ p < 1/2, where p is
    the duration divided by the period. The volume is its probability for a
    uniform phase on [0,1]. Rotation invariance and the general N-task law are
    not formalized here.
    Source: https://mathoverflow.net/questions/81728
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (p : ℝ) (hp : 0 ≤ p) (hp2 : p < 1 / 2),
    MeasureTheory.volume (Set.Icc (0 : ℝ) p ∪ Set.Icc (1 - p) 1) = ENNReal.ofReal (2 * p) := by
  sorry

end OMA.S_mo_81728
