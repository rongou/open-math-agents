import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H1.R1.H3.lean (via LTS Wiki)
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R2.H3 := by
  intro n hn
  have hbound := card_odd_primeFactors_le hn
  have herase : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) := by
    ext p
    simp [Finset.mem_erase, Finset.mem_filter, and_comm]
  rw [herase]
  exact hbound
