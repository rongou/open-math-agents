import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R2_H2_R1_H2_R1
open Finset

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H2.R2.H2.R1.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro p n hp
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : n ≤ 2 * n) (Nat.lt_add_one (Nat.log p (2 * n)))]
  apply card_le_card
  intro j hj
  rw [mem_filter, mem_Icc] at hj
  rw [mem_filter, mem_Ico]
  refine ⟨⟨hj.1.1, by omega⟩, ?_⟩
  rw [show 2 * n - n = n by omega]
  omega
