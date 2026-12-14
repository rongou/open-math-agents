import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1_H1_R1
open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1_H1_R1.H2 := by
  intro N q hq c
  have hsum : ∑ t : Fin q, ((Icc 1 N).filter (fun n => c n = t)).card = N := by
    rw [← card_eq_sum_card_fiberwise (f := c) (s := Icc 1 N)
      (t := univ) (by intro x _; simp)]
    simp
  by_contra h
  push_neg at h
  have hlt := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin q)))
    ⟨⟨0, hq⟩, mem_univ _⟩ (fun t _ => h t)
  rw [← mul_sum, hsum] at hlt
  simp at hlt
