import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H3.R2.H1
-- Credit: @quenzburn


open Finset

namespace T3

lemma cop (p e : ℕ) : Nat.Coprime (1 + p ^ e) (p ^ e) := by
  rw [Nat.coprime_add_self_left]; exact Nat.coprime_one_left _

open Finset

end T3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R2.H1
  exact T3.cop
