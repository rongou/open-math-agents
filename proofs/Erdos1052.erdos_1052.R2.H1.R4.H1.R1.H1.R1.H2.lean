import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1.H2 := by
  intro M E e
  induction E using Finset.induction_on with
  | empty => simp
  | @insert p E hp ih =>
    intro hprime hbound
    have pp := hprime p (Finset.mem_insert_self p E)
    have hsub (q : ℕ) (hq : q ∈ E) : q ∈ insert p E := Finset.mem_insert_of_mem hq
    rw [Finset.prod_insert hp]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact Nat.coprime_pow_primes _ _ pp (hprime q (hsub q hq))
        (fun heq => hp (heq ▸ hq))
    · exact Nat.dvd_factorial (pow_pos pp.pos _) (hbound p (Finset.mem_insert_self p E))
    · exact ih (fun q hq => hprime q (hsub q hq)) (fun q hq => hbound q (hsub q hq))
