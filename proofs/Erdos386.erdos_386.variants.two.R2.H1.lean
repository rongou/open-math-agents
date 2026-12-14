import OMAReductions.R_Erdos386_erdos_386_variants_two_R2
import Mathlib

open Nat Finset in
theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R2.H1 := by
  intro h
  refine Filter.frequently_atTop.2 fun N => ?_
  obtain ⟨n, hn, hsq, a, b, hab⟩ := h N
  refine ⟨n, le_of_max_le_left hn, by omega, count Nat.Prime a, count Nat.Prime (b + 1), ?_⟩
  have hinf := infinite_setOfPred_prime
  rw [choose_two_right, ← prod_primeFactors_of_squarefree hsq, ← prod_image (f := fun r => r) fun i _ j _ e => nth_injective hinf e]
  congr 1
  ext r
  simp only [mem_image, mem_Ico, mem_primeFactors]
  constructor
  · rintro ⟨hpr, hd, -⟩
    obtain ⟨ha, hb⟩ := (hab r hpr).1 hd
    exact ⟨count Nat.Prime r, ⟨(count_le_iff_le_nth hinf).2 (by rwa [nth_count hpr]), (lt_nth_iff_count_lt hinf).2 (by rw [nth_count hpr]; omega)⟩, nth_count hpr⟩
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    rw [count_le_iff_le_nth hinf] at h1
    rw [lt_nth_iff_count_lt hinf] at h2
    exact ⟨nth_mem_of_infinite hinf i, (hab _ (nth_mem_of_infinite hinf i)).2 ⟨h1, by omega⟩, hsq.ne_zero⟩
