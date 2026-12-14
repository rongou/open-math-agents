import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R3.H3.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R3.H3.R1.H2.R2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R2.H1 := by
  intro p X hp
  show _ ≤ _
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter, Finset.mem_Ico] at hj
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨hj.1.1, ?_⟩, hj.2⟩
  have h2 := hp.two_le
  have hd := hj.2
  set q := X / p ^ (j - 1) with hqdef
  have hr : 1 ≤ q % p := by omega
  have hq : 1 ≤ q := le_trans hr (Nat.mod_le _ _)
  have hpow : p ^ (j - 1) ≤ X := (Nat.one_le_div_iff (pow_pos hp.pos _)).mp hq
  have := Nat.le_log_of_pow_le hp.one_lt hpow
  omega
