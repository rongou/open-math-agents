import OMAStatements.S_arxiv_2201_05175
import Mathlib

open OMA.S_arxiv_2201_05175

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05175.main := by
  intro σ n j hn hj i
  rcases hn i with ⟨ha, hb, hc⟩
  have hd := (hn (i+1)).1
  have hm := hj (i-1)
  have hz := hj i
  have hp := hj (i+1)
  simp only [sub_add_cancel] at hm
  simp only [update, add_sub_cancel_right]
  refine ⟨by omega, by omega, ?_⟩
  rw [add_sub_assoc]
  have h : j (i-1) - j i = 0 ∨ j (i-1) - j i = 2 ∨ j (i-1) - j i = -2 := by omega
  rcases h with h | h | h <;> rw [h] <;> push_cast <;> simp [hc, ZMod.natCast_self]
  norm_cast
  trivial
