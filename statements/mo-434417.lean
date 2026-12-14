import Mathlib

/-!
# The matrix representation of an interval graph

Source: https://mathoverflow.net/questions/434417
Credit: @marcusbuffett

A symmetric adjacency matrix represents an interval graph precisely when a
simultaneous permutation of rows and columns makes the entries strictly
above the diagonal in each row a block of ones followed by a block of
zeros. The row cutoff indices provide integer interval endpoints.
-/

namespace OMA.S_mo_434417

/-- Adjacency expressed by overlap of nonempty closed real intervals. -/
def HasIntervals {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ l r : Fin n → ℝ, (∀ i, l i ≤ r i) ∧
    ∀ i j, i ≠ j → (G.Adj i j ↔ l i ≤ r j ∧ l j ≤ r i)

/-- Consecutive ones to the right of each diagonal entry after reindexing. -/
def HasRowCutoffs {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∃ r : Fin n → Fin n, (∀ i, i ≤ r i) ∧
    ∀ i j, i < j → (G.Adj (e i) (e j) ↔ j ≤ r i)

theorem main :
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), HasIntervals G ↔ HasRowCutoffs G := by
  sorry

end OMA.S_mo_434417
