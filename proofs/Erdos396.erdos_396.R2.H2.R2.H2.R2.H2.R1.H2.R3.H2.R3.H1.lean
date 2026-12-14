import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3.H1 := by
  intro T C G hG hC
  refine ⟨Finset.range T \ G, Finset.sdiff_subset, ?_, ?_⟩
  · have h1 : (Finset.range T \ G).card = T - G.card := by
      rw [Finset.card_sdiff_of_subset hG, Finset.card_range]
    have h2 : G.card ≤ T := by simpa using Finset.card_le_card hG
    omega
  · intro t ht hn
    by_contra h
    exact hn (by simp [Finset.mem_sdiff, Finset.mem_range, ht, h])
