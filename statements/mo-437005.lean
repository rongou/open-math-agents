import Mathlib
/-! # In search of a quick proof that groups acting freely on R-trees are linear
https://mathoverflow.net/questions/437005

A nonprincipal ultrapower of the integers is uncountable, so it cannot have a
countable finite-index subgroup. -/
namespace OMA.S_mo_437005
open Filter
abbrev StarZ (U : Ultrafilter ℕ) := Germ (U : Filter ℕ) ℤ
abbrev Ambient (U : Ultrafilter ℕ) := Matrix.SpecialLinearGroup (Fin 2) (StarZ U)
theorem main : ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop →
    ¬ ∃ H : Subgroup (Ambient U), H.FiniteIndex ∧ Countable H := by sorry
end OMA.S_mo_437005
