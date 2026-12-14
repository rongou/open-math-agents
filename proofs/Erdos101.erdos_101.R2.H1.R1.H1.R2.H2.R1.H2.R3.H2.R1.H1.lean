import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3_H2_R1
import Mathlib
-- Step Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R1.H2.R2
-- Credit: @weed1231


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3_H2_R1.H1 := by
  intro S T hinj
  calc T.card ≤ (Finset.univ : Finset (S × S)).card :=
        Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1)) (fun _ _ => Finset.mem_univ _)
          fun a ha b hb h => hinj ha hb (by simp_all [Prod.ext_iff])
    _ = S.card ^ 2 := by simp [sq]
