import OMAStatements.S_mo_81674
import Mathlib

open OMA.S_mo_81674 in
theorem OMA.det81674 {n : ℕ} : ∀ (k : ℕ) (R : Finset (Square n)), R.card = k → ∀ prior,
    Forces true R prior ∨ Forces false R prior := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro R hR prior
    by_cases h : ∃ s ∈ R, Cuts prior s ∧ ∃ next, Legal next (R.erase s) ∧ Forces false (R.erase s) next
    · obtain ⟨s, hs, hc, next, hl, hf⟩ := h
      exact Or.inl (Forces.move hs hc hl hf)
    · right
      refine Forces.reply ?_
      intro s hs hc next hl
      have hcard : (R.erase s).card < k := by
        rw [Finset.card_erase_of_mem hs]; have := Finset.card_pos.mpr ⟨s, hs⟩; omega
      rcases ih _ hcard (R.erase s) rfl next with h1 | h1
      · exact h1
      · exact absurd ⟨s, hs, hc, next, hl, h1⟩ h

open OMA.S_mo_81674 in
theorem OMA.solution : type_of% @OMA.S_mo_81674.main := by
  intro n grid
  by_cases h : ∃ first : Line, Legal first grid ∧ Forces false grid first
  · exact Or.inl h
  · right; intro first hl
    rcases OMA.det81674 _ grid rfl first with h1 | h1
    · exact h1
    · exact absurd ⟨first, hl, h1⟩ h
