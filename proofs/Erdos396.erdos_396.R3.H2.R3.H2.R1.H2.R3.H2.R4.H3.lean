import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R4
open Nat

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R4.H3 := by
  intro p n hp ⟨r, hr⟩
  have hquot := div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, mod_mul_right_div_self] at hquot
  have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    calc p ^ (r + 1)
        = p ^ r * p := by rw [pow_succ]
      _ ≤ p ^ r * (2 * ((n / p ^ r) % p)) := mul_le_mul_left _ hr
      _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (n % (p ^ r * p)) := mul_le_mul_left 2 hquot
      _ = 2 * (n % p ^ (r + 1)) := by rw [pow_succ]
  have hle_nn : p ^ (r + 1) ≤ n + n := by
    have := mod_le n (p ^ (r + 1))
    omega
  have hlog : r + 1 ≤ log p (n + n) := le_log_of_pow_le hp.one_lt hle_nn
  rw [centralBinom_eq_two_mul_choose, two_mul,
    factorization_choose' hp (lt_succ_self (log p (n + n)))]
  exact Finset.card_pos.mpr ⟨r + 1, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨succ_pos _, lt_succ_of_le hlog⟩, by omega⟩⟩
