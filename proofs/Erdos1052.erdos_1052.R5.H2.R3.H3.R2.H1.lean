import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2.H1 := by
  intro n q hn hq hodd hd
  let Q := q ^ n.factorization q
  let m := ordCompl[q] n
  let S := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  have hm : 0 < m := Nat.ordCompl_pos q hn.2.ne'
  have hQ : Q * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hf : m.factorization = n.factorization.erase q := Nat.factorization_ordCompl n q
  have hs : m.primeFactors = n.primeFactors.erase q := by
    simpa using congrArg Finsupp.support hf
  have hval (p : ℕ) (hp : p ≠ q) : m.factorization p = n.factorization p := by
    rw [hf, Finsupp.erase_ne hp]
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, hn.2.ne'⟩
  have hprod : S = ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) := by
    dsimp only [S]
    rw [hs]
    exact Finset.prod_congr rfl fun p hp => by rw [hval p (Finset.mem_erase.mp hp).1]
  have hbalance : (1 + Q) * S = 2 * (Q * m) := by
    rw [hprod, hQ, ← OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn]
    exact Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hmem
  have hlt : S < 2 * m := by
    by_contra! h
    have := Nat.mul_le_mul_left (1 + Q) h
    nlinarith
  refine ⟨m, 2 * m - S, hm, by omega, (Nat.coprime_ordCompl hq hn.2.ne').symm, ?_, ?_, ?_⟩
  · simpa only [Nat.factorization_def _ Nat.prime_two] using hval 2 (by omega)
  · change S + (2 * m - S) = 2 * m
    omega
  · rw [Nat.sub_mul, Nat.mul_comm S, hbalance]
    exact Nat.sub_eq_of_eq_add (by ring)
