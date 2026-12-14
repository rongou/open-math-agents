import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic

/-!
# Optimal clockwise segment chains with lengths 1 through n

Source: https://mathoverflow.net/questions/117370
Credit: @gjervis-max

The source asks which orders of the lengths and clockwise turns maximize the
endpoint distance. Reflecting the chain changes clockwise turns to increasing
headings without changing that distance. Here there are n turns and n + 1
segments. The proposed search restricts the turns to orders that decrease and
then increase, and assigns lengths in order of their projection for some
direction between the first and last headings. A maximizing order is found
among these candidates.

The related mo-442949 formalization concerns unimodality of the lengths.
The additional condition here concerns the order of the turns.
-/

namespace OMA.S_mo_117370

open scoped BigOperators

def heading {n : ℕ} (turn : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), turn j

def orderedLength {n : ℕ} (perm : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) : ℝ :=
  ((perm i).val : ℝ) + 1

noncomputable def endpointSquared {n : ℕ} (len : Fin (n + 1) → ℝ)
    (turn : Fin n → ℝ) : ℝ :=
  Complex.normSq (∑ i, (len i : ℂ) *
    (⟨Real.cos (heading turn i), Real.sin (heading turn i)⟩ : ℂ))

/-- A sequence with no interior value greater than both enclosing values
can be listed in nonincreasing order up to a minimum, then nondecreasing. -/
def DecreasesThenIncreases {n : ℕ} (turn : Fin n → ℝ) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → turn j ≤ max (turn i) (turn k)

/-- For this direction, larger projections receive larger lengths. -/
noncomputable def OrderedByProjection {n : ℕ} (len : Fin (n + 1) → ℝ)
    (turn : Fin n → ℝ) (direction : ℝ) : Prop :=
  ∀ i j : Fin (n + 1),
    Real.cos (heading turn i - direction) < Real.cos (heading turn j - direction) →
      len i ≤ len j

theorem main :
    ∀ (n : ℕ) (turn : Fin n → ℝ), (∀ j, 0 < turn j) →
      (∑ j, turn j) ≤ Real.pi / 2 →
      ∃ (lenOrder : Equiv.Perm (Fin (n + 1))) (turnOrder : Equiv.Perm (Fin n)),
        DecreasesThenIncreases (turn ∘ turnOrder) ∧
        (∃ direction ∈ Set.Icc 0 (∑ j, turn j),
          OrderedByProjection (orderedLength lenOrder) (turn ∘ turnOrder) direction) ∧
        ∀ (otherLen : Equiv.Perm (Fin (n + 1))) (otherTurn : Equiv.Perm (Fin n)),
          endpointSquared (orderedLength otherLen) (turn ∘ otherTurn) ≤
            endpointSquared (orderedLength lenOrder) (turn ∘ turnOrder) := by
  sorry

end OMA.S_mo_117370
