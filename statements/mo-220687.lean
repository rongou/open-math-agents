import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Set.Countable

/-!
# "Nicely" strong measure zero sets

Source: https://mathoverflow.net/questions/220687 (question body: a set `X ⊆ ℝ` has strong measure
zero if for every `f : ℕ → ℕ` there is a sequence of rational open intervals `I_n` of length
`2^(-f(n))` covering `X`).
Credit: @yhay81

We define `IsStrongMeasureZero (X : Set ℝ)` directly via rational-endpoint open intervals
`Set.Ioo (a n : ℝ) ((a n : ℝ) + (2 : ℝ) ^ (-(f n : ℤ)))` (`a : ℕ → ℚ`). We state the two
foundational properties:
1. Every countable subset `X : Set ℝ` (`X.Countable`) has strong measure zero.
2. Every strong measure zero subset `X : Set ℝ` has Lebesgue measure zero
   (`MeasureTheory.volume X = 0`).

Not stated here: Borel's conjecture or topological complexity ("nicely strong measure zero") of
the covering functional `f ↦ g`.
-/

namespace OMA.S_mo_220687

/-- A set `X ⊆ ℝ` has strong measure zero if for every `f : ℕ → ℕ` it can be covered by rational
open intervals of lengths `2 ^ (-f n)`. -/
def IsStrongMeasureZero (X : Set ℝ) : Prop :=
  ∀ f : ℕ → ℕ, ∃ a : ℕ → ℚ,
    X ⊆ ⋃ n : ℕ, Set.Ioo (a n : ℝ) ((a n : ℝ) + (2 : ℝ) ^ (-(f n : ℤ)))

theorem main :
    (∀ X : Set ℝ, X.Countable → IsStrongMeasureZero X) ∧
    (∀ X : Set ℝ, IsStrongMeasureZero X → MeasureTheory.volume X = 0) := by
  sorry

end OMA.S_mo_220687
