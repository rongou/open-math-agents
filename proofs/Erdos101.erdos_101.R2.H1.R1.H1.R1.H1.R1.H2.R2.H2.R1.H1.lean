import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1
import Mathlib
-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H2.R2
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro S T hinj
  have hg : Set.InjOn (fun t : S × S × S => (t.1, t.2.1)) (T : Set (S × S × S)) := by
    intro a ha b hb hab
    apply hinj ha hb
    simp only [Prod.mk.injEq] at hab
    simp only [hab.1, hab.2]
  calc T.card ≤ (Finset.univ : Finset (S × S)).card :=
        Finset.card_le_card_of_injOn _ (by intro x _; exact Finset.mem_univ _) hg
    _ = S.card ^ 2 := by simp [Finset.card_univ, Fintype.card_prod, sq]
