import OMAStatements.S_oeis_a205827

open OMA.S_oeis_a205827

private theorem prime_pos (k : ℕ) : 0 < p k := by
  unfold p
  exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)).pos

theorem OMA.solution : type_of% @OMA.S_oeis_a205827.main := by
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  have hp := prime_pos k
  have hq := prime_pos (k + 1)
  rw [← Real.log_lt_log_iff (pow_pos (div_pos hq hp) k) hp,
      ← Real.log_lt_log_iff (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hp _),
      Real.log_pow, Real.log_div hq.ne' hp.ne', Real.log_rpow hq, Real.log_rpow hp,
      one_div_mul_eq_div, one_div_mul_eq_div,
      div_lt_div_iff₀ (by positivity) (by exact_mod_cast (show 0 < k by omega))]
  constructor <;> intro h <;> nlinarith

