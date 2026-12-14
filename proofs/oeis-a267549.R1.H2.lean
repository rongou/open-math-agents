import OMAReductions.R_oeis_a267549_R1
import Mathlib

open OMA.S_oeis_a267549

theorem nthq (j q : ℕ) (hq : Nat.Prime q) (hc : Nat.count Nat.Prime q = j) :
    Nat.nth Nat.Prime j = q := by
  rw [← hc]; exact Nat.nth_count hq

theorem wit (k a b : ℕ) (hk : 1 ≤ k) (ha : Nat.nth Nat.Prime (k - 1) = a)
    (hb : Nat.nth Nat.Prime k = b) (h : a ^ 2 / k ^ 2 ≤ b - a) :
    a ∈ {q : ℕ | ∃ k : ℕ, 1 ≤ k ∧ q = prime k ∧ prime k ^ 2 / k ^ 2 ≤ prime (k + 1) - prime k} := by
  refine ⟨k, hk, ?_, ?_⟩
  · simp [prime, ha]
  · simp only [prime, Nat.add_sub_cancel, ha, hb]; exact h

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a267549_R1.H2 := by
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact wit 2 3 5 (by norm_num) (nthq 1 3 (by norm_num) (by decide +kernel))
      (nthq 2 5 (by norm_num) (by decide +kernel)) (by norm_num)
  · exact wit 3 5 7 (by norm_num) (nthq 2 5 (by norm_num) (by decide +kernel))
      (nthq 3 7 (by norm_num) (by decide +kernel)) (by norm_num)
  · exact wit 4 7 11 (by norm_num) (nthq 3 7 (by norm_num) (by decide +kernel))
      (nthq 4 11 (by norm_num) (by decide +kernel)) (by norm_num)
  · exact wit 6 13 17 (by norm_num) (nthq 5 13 (by norm_num) (by decide +kernel))
      (nthq 6 17 (by norm_num) (by decide +kernel)) (by norm_num)
  · exact wit 9 23 29 (by norm_num) (nthq 8 23 (by norm_num) (by decide +kernel))
      (nthq 9 29 (by norm_num) (by decide +kernel)) (by norm_num)
  · exact wit 30 113 127 (by norm_num) (nthq 29 113 (by norm_num) (by decide +kernel))
      (nthq 30 127 (by norm_num) (by decide +kernel)) (by norm_num)
