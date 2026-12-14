import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2
import Mathlib

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2.H2 := by
  intro n p r hp hd
  have hc : p ^ (r + 1) ≤ n % p ^ (r + 1) + n % p ^ (r + 1) := by
    have h1 := Nat.mul_le_mul_left (p ^ r) hd
    have h2 := Nat.mul_div_le (n % p ^ (r + 1)) (p ^ r)
    rw [pow_succ, Nat.mod_mul_right_div_self] at h2
    rw [pow_succ] at *
    nlinarith
  apply Nat.dvd_of_factorization_pos
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < r + 2 + Nat.log p (n + n))]
  exact (card_pos.mpr ⟨r + 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hc⟩⟩).ne'

-- retrigger check post-merge
