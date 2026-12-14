import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2.H1 := by
  intro n q hn hq hfive hdvd hsimple
  let m := n / q
  let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  change m.Coprime q ∧ padicValNat 2 m = padicValNat 2 n ∧
    0 < 2 * m - s ∧ s = q * (2 * m - s)
  have heq : q * m = n := Nat.mul_div_cancel' hdvd
  have hm : m ≠ 0 := by
    intro h
    simp [h] at heq
    exact hn.2.ne' heq.symm
  have hfac : n.factorization = q.factorization + m.factorization := by
    rw [← heq, Nat.factorization_mul hq.ne_zero hm]
  have hnd : ¬ q ∣ m := by
    intro h
    have := hq.factorization_pos_of_dvd hm h
    rw [hfac, Finsupp.add_apply, hq.factorization_self] at hsimple
    omega
  have hother (p : ℕ) (hp : q ≠ p) : n.factorization p = m.factorization p := by
    simp [hfac, hq.factorization, Finsupp.single_apply, hp]
  refine ⟨(hq.coprime_iff_not_dvd.mpr hnd).symm, ?_, ?_⟩
  · simpa only [← Nat.factorization_def _ Nat.prime_two] using
      (hother 2 (by omega)).symm
  have hnot : q ∉ m.primeFactors := fun h => hnd (Nat.dvd_of_mem_primeFactors h)
  have hset : n.primeFactors = insert q m.primeFactors := by
    rw [← heq, Nat.primeFactors_mul hq.ne_zero hm, hq.primeFactors]
    simp
  have hprod := OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn
  rw [hset, Finset.prod_insert hnot, hsimple, pow_one] at hprod
  have hrest : (∏ p ∈ m.primeFactors, (1 + p ^ n.factorization p)) = s := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [hother p (fun e => hnot (e ▸ hp))]
  rw [hrest, ← heq] at hprod
  have hs : 0 < s := Finset.prod_pos fun p hp => by positivity
  have hlt : s < 2 * m := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left q h]
  have hadd : 2 * m - s + s = 2 * m := Nat.sub_add_cancel hlt.le
  refine ⟨by omega, ?_⟩
  nlinarith [congrArg (q * ·) hadd]
