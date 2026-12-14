import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Countable sets of reals have Lebesgue measure zero and sub-continuum sets have empty interior

Source: https://mathoverflow.net/questions/268889 (question body and comments 1-2).
In discussing gap-two Sierpinski sets and subsets `Y ⊆ ℝ` of cardinality strictly less than the
continuum `𝔠`, comment 1 notes that any such set has inner measure `0` (in particular, it
contains no nonempty open interval and has empty interior), alongside the basic fact that
countable subsets of `ℝ` have Lebesgue measure `0`. We formalize both statements:
(1) every countable subset `S : Set ℝ` satisfies `MeasureTheory.volume S = 0`;
(2) every subset `Y : Set ℝ` with `Cardinal.mk Y < Cardinal.continuum` contains no nonempty
open interval `Set.Ioo a b` (`a < b`) and satisfies `interior Y = ∅`.
Credit: @yhay81

Not stated here: the open set-theoretic consistency question on the existence of a set
`X ⊆ ℝ` of size `ℵ_3` whose measure-zero subsets are precisely those of cardinality `≤ ℵ_1`,
or the full Cantor-Bendixson theorem for uncountable closed sets.
-/

namespace OMA.S_mo_268889

open MeasureTheory

theorem main :
    (∀ S : Set ℝ, S.Countable → (volume : Measure ℝ) S = 0) ∧
    (∀ Y : Set ℝ, Cardinal.mk Y < Cardinal.continuum →
      (∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ Y) ∧ interior Y = ∅) := by
  sorry

end OMA.S_mo_268889
