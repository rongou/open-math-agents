import OMAReductions.R_erdos_176_R1
open Finset in
theorem OMA.solution : OMA.R_erdos_176_R1.H1 := by
  intro k hk N hN f hf
  by_contra! h
  rw [sq] at hN
  have s (b) (_ : 1 ≤ b) (_ : b + k ≤ N) : f (b + k) = f b := by
    have := h b 1 (by omega) le_rfl (by omega)
    have := h (b + 1) 1 (by omega) le_rfl (by omega)
    have := sum_range_sub (fun i => f (b + i)) k
    simp_all [add_assoc, add_comm 1]; omega
  have p (i) (_ : i < k) : f (1 + i * k) = f 1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [← ih (by omega), ← s (1 + i * k) (by omega) (by nlinarith)]; ring_nf
  have := h 1 k le_rfl hk (by rw [Nat.sub_one_mul]; have := Nat.le_mul_self k; omega)
  rw [sum_congr rfl fun i hi => p i (mem_range.1 hi)] at this
  rcases hf 1 with g | g <;> simp [g] at this <;> omega
