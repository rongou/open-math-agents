import OMAReductions.R_oeis_a128939_R1
import Mathlib

open OMA.S_oeis_a128939

theorem OMA.solution : OMA.R_oeis_a128939_R1.H1 := by
  intro n _
  unfold prediction products
  split_ifs with h4 h3
  · refine ⟨List.replicate n 1, ?_, ?_, ?_⟩
    · intro p hp; rw [List.eq_of_mem_replicate hp]
    · simp
    · simp
  · refine ⟨7 :: List.replicate (n / 4 - 1) 4, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rfl
      · rw [List.eq_of_mem_replicate hp]
    · simp only [List.sum_cons, List.sum_replicate, smul_eq_mul]; omega
    · simp [List.prod_replicate]
  · refine ⟨List.replicate (n / 4) 4 ++ List.replicate (n % 4) 1, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · rw [List.eq_of_mem_replicate hp]
      · rw [List.eq_of_mem_replicate hp]
    · simp only [List.sum_append, List.sum_replicate, smul_eq_mul]; omega
    · simp [List.prod_replicate]
