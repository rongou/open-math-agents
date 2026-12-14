import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2
open Finset

-- Shorter proof: @br4ndyc0ke; first-solve credit is preserved.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2.H1 := by
  intro n S hn h
  simpa using card_le_card (show S.filter (fun p => p ∣ n) ⊆ Icc 1 n from
    fun p hp => mem_Icc.mpr ⟨h p (mem_filter.1 hp).1,
      Nat.le_of_dvd hn (mem_filter.1 hp).2⟩)
