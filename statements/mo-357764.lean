import Mathlib

/-!
# Constraints on pointwise local Hölder exponents

Source: https://mathoverflow.net/questions/357764
Credit: @marcusbuffett
-/

namespace OMA.S_mo_357764

open Set
open scoped NNReal ENNReal

/-- An exponent certifiable on an interval of positive length containing (x).
The point (x) may be an endpoint. -/
def certifies (f : ℝ → ℝ) (x : ℝ) (α : ℝ≥0) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ x ∈ Icc a b ∧
    ∃ C : ℝ≥0, HolderOnWith C α f (Icc a b)

/-- Every strict superlevel set of the local exponent on the unit interval is a union
of nondegenerate closed intervals. -/
theorem main :
    ∀ (f : ℝ → ℝ), ContinuousOn f (Icc 0 1) → ∀ r : ℝ≥0∞,
    {x : ℝ | r < sSup {s : ℝ≥0∞ | ∃ α : ℝ≥0, s = ↑α ∧ certifies f x α}} =
    ⋃ (a : ℝ) (b : ℝ)
      (_ : 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        ∃ (α C : ℝ≥0), r < (α : ℝ≥0∞) ∧ HolderOnWith C α f (Icc a b)),
      Icc a b := by
  sorry

end OMA.S_mo_357764
