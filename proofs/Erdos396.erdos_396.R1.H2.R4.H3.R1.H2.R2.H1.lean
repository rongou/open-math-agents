import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2.H1 := by
  intro p e m hp
  have balance (n : ℕ) :
      n.centralBinom.factorization p + n.factorial.factorization p +
        n.factorial.factorization p = (n + n).factorial.factorization p := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n n)
    rw [Nat.add_sub_cancel] at h
    have hv := congrArg (fun a : ℕ => a.factorization p) h
    simpa [Nat.centralBinom, two_mul, Nat.factorization_mul,
      Nat.factorial_ne_zero, Nat.choose_pos (Nat.le_add_left n n) |>.ne',
      mul_ne_zero] using hv
  induction e with
  | zero => simp
  | succ e ih =>
    let n := p ^ e * m
    change (p ^ (e + 1) * m).centralBinom.factorization p = _
    rw [pow_succ', mul_assoc]
    change (p * n).centralBinom.factorization p = _
    have h := balance (p * n)
    rw [← mul_add, Nat.factorization_factorial_mul hp,
      Nat.factorization_factorial_mul hp] at h
    exact (show (p * n).centralBinom.factorization p = n.centralBinom.factorization p by
      have := balance n
      omega).trans ih
