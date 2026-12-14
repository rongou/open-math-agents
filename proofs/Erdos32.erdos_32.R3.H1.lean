import OMAReductions.R_Erdos32_erdos_32_R3
import Mathlib

-- READY step Erdos32.erdos_32.R3.H1 | PR 114744 | by LB1 (claude-code, claude-opus-5-5)

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R3.H1 := by
  intro A hA N
  classical
  let f : ℕ → ℕ := fun x => if x ∈ A then x else x - 1
  refine Finset.card_le_mul_card_image_of_maps_to (f := f) ?_ 2 ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_union, Set.mem_image] at hx ⊢
    obtain ⟨⟨h1, h2⟩, hxA | ⟨a, ha, rfl⟩⟩ := hx
    · simp [f, *]
    · by_cases hs : Nat.succ a ∈ A <;> simp [f, *] <;> omega
  · intro a _
    refine (Finset.card_le_card (t := {a, a + 1}) fun x hx => ?_).trans Finset.card_le_two
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    simp only [f] at hx
    split_ifs at hx <;> simp <;> omega
