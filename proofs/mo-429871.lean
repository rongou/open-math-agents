import OMAStatements.S_mo_429871
import Mathlib

open OMA.S_mo_429871 in
theorem OMA.solution : type_of% @OMA.S_mo_429871.main := by
  intro C hC x
  have h1 : liveNeighbours C x ≤ (C.erase x).card := by
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_filter] at hy
    exact Finset.mem_erase.mpr ⟨hy.2.1, hy.1⟩
  rintro (⟨hx, h⟩ | ⟨hx, h⟩)
  · rw [Finset.card_erase_of_mem hx] at h1
    omega
  · rw [Finset.erase_eq_of_notMem hx] at h1
    omega
