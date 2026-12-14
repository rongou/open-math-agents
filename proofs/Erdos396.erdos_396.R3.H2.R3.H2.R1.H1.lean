import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1.H1 := fun p n hp => by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' (b := n + n + 1) hp
    (by have := Nat.log_le_self p (n + n); omega), Finset.card_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  have q := pow_pos hp.pos j
  have := Nat.mod_add_div n (p ^ j)
  split_ifs with c
  · rw [show n + n = n % p ^ j + n % p ^ j + p ^ j * (2 * (n / p ^ j)) by linarith,
      Nat.add_mul_div_left _ _ q, Nat.add_sub_cancel]
    exact Nat.div_pos c q
  · omega
