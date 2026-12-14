import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2

/-! Legendre’s factorial formula converts the logarithmic bound to a digit-sum bound. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2.H1 := by
  intro n m p u hp hm hu hsize
  have : Fact p.Prime := ⟨hp⟩
  have hbudget := (Nat.div_lt_iff_lt_mul hu).2 (Nat.log_lt_of_lt_pow hm.ne' hsize)
  have hle := Nat.mul_le_mul_left (p - 1) (Nat.le_of_lt_succ hbudget)
  rw [Nat.factorization_def _ hp] at hle
  have hprod := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [← Nat.centralBinom_eq_two_mul_choose, show 2 * n - n = n by omega] at hprod
  have hv := congrArg (fun a => (p - 1) * padicValNat p a) hprod
  rw [padicValNat.mul (mul_ne_zero (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n))
    (Nat.factorial_ne_zero n), padicValNat.mul (Nat.centralBinom_ne_zero n)
    (Nat.factorial_ne_zero n)] at hv
  simp only [Nat.mul_add, sub_one_mul_padicValNat_factorial] at hv
  have := Nat.digit_sum_le p n
  have := Nat.digit_sum_le p (2 * n)
  omega
