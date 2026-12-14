import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1
-- Credit: @weed1231
-- Shorter proof: @Titan-MP
-- Write n = i + p * c with i < p; Nat.mod_mul splits n % (p * p ^ j) into n % p + p * (n / p % p ^ j).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro n p i j hip hin hd
  obtain ⟨c, hc⟩ := hd
  have hp : 0 < p := by omega
  have hn : n = i + p * c := by omega
  rw [hc, Nat.mul_div_cancel_left _ hp, Nat.pow_succ', Nat.mod_mul, hn,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hip, Nat.zero_add, Nat.add_comm]
