import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H2_R2.H1 := by
  intro T e m B
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    intro primes bounds
    have pp := primes p (Finset.mem_insert_self p T)
    have cop : Nat.Coprime (p ^ e p) (∏ q ∈ T, q ^ e q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply Nat.Coprime.pow
      exact (Nat.coprime_primes pp (primes q (Finset.mem_insert_of_mem hq))).mpr
        (fun he => hp (he ▸ hq))
    rw [Finset.prod_insert hp, Nat.gcd_comm]
    apply dvd_trans (gcd_mul_dvd_mul_gcd m _ _)
    apply (cop.gcd_both m m).mul_dvd_of_dvd_of_dvd
    · rw [Nat.gcd_comm]
      exact Nat.dvd_factorial (Nat.gcd_pos_of_pos_left m (pow_pos pp.pos _))
        (bounds p (Finset.mem_insert_self p T))
    · rw [Nat.gcd_comm]
      exact ih (fun q hq => primes q (Finset.mem_insert_of_mem hq))
        (fun q hq => bounds q (Finset.mem_insert_of_mem hq))
