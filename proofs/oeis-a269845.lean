import OMAStatements.S_oeis_a269845
import Mathlib

open Finset OMA.S_oeis_a269845

theorem sp (f : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ range (2 * n), f k = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n <;> simp [sum_range_succ, mul_add, *] <;> ring

theorem sqsum (n : ℕ) : 6 * ∑ i ∈ range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n <;> simp [sum_range_succ, mul_add, *] <;> ring

theorem ro (n : ℕ) : 3 * rowSum n = n * (n + 1) * (2 * n + 1) := by
  rw [rowSum, sp, sum_congr rfl fun i hi => show T n (2 * i) + T n (2 * i + 1) = (n - i) ^ 2 + (i + 1) ^ 2 by
    rw [mem_range] at hi; rw [T, T, if_neg (by omega), if_pos (by omega)]; congr 2 <;> omega,
    sum_add_distrib, ← sum_range_reflect, sum_congr rfl fun i hi => show (n - (n - 1 - i)) ^ 2 = (i + 1) ^ 2 by
    rw [mem_range] at hi; congr 1; omega]
  have := sqsum n
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a269845.main := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h := ro (2 * r + 1)
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, A100157,
      Nat.sub_eq_of_eq_add (by ring : 16 * (r + 1) ^ 3 = 4 * r * (4 * r ^ 2 + 9 * r + 6) + 4 + 12 * (r + 1) ^ 2)]
    ring_nf at h ⊢
    omega
  · have h := ro (2 * m)
    rw [A258582]
    ring_nf at h ⊢
    omega
