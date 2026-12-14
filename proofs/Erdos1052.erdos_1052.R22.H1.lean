import OMAReductions.R_Erdos1052_erdos_1052_R22

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R22.H1 := by
  intro n hn hprod
  have hn0 : n ≠ 0 := hn.ne'
  have hbi : n.primeFactors.biUnion (fun p => (1 + p ^ n.factorization p).primeFactors.erase 2) =
      n.primeFactors.erase 2 := by
    ext q
    rw [Finset.mem_biUnion, Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨p, hp, hq⟩
      rw [Finset.mem_erase, Nat.mem_primeFactors] at hq
      obtain ⟨hqne2, hqp, hqdvd, _⟩ := hq
      refine ⟨hqne2, hqp, ?_, hn0⟩
      have hq2n : q ∣ 2 * n := hqdvd.trans (by rw [← hprod]; exact Finset.dvd_prod_of_mem _ hp)
      have hcop : Nat.Coprime q 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        intro h2q
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp h2q
        exact hqne2 this.symm
      exact hcop.dvd_of_dvd_mul_left hq2n
    · rintro ⟨hqne2, hqp, hqn, _⟩
      have hq2n : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
        rw [hprod]; exact hqn.trans (dvd_mul_left n 2)
      obtain ⟨p, hp, hqp_dvd⟩ := ((Nat.Prime.prime hqp).dvd_finset_prod_iff
        (fun p => 1 + p ^ n.factorization p)).mp hq2n
      exact ⟨p, hp, Finset.mem_erase.mpr ⟨hqne2, Nat.mem_primeFactors.mpr ⟨hqp, hqp_dvd, by positivity⟩⟩⟩
  have hirr : ∀ p ∈ n.primeFactors, p ∉ (1 + p ^ n.factorization p).primeFactors := by
    intro p hp hmem
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 1 ≤ n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hpdvd : p ∣ 1 + p ^ n.factorization p := Nat.dvd_of_mem_primeFactors hmem
    have hppow : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
    exact hpp.not_dvd_one ((Nat.dvd_add_left hppow).mp hpdvd)
  have hsink : ∀ p ∈ n.primeFactors.erase 2,
      ((1 + p ^ n.factorization p).primeFactors.erase 2 = ∅ ↔
        1 + p ^ n.factorization p = 2 ^ ((1 + p ^ n.factorization p).factorization 2)) := by
    intro p hp
    set m := 1 + p ^ n.factorization p
    have hm0 : m ≠ 0 := by positivity
    constructor
    · intro hemp
      obtain ⟨k, hk⟩ : ∃ k, m = 2 ^ k := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hm0 fun {d} hd hdn => by
        by_contra h
        have : d ∈ m.primeFactors.erase 2 := by simp [h, hd, hdn, hm0]
        simp [hemp] at this⟩
      simp [hk, Nat.prime_two.factorization_self]
    · intro hpow
      ext q
      simp only [Finset.notMem_empty, iff_false, Finset.mem_erase, Nat.mem_primeFactors]
      rintro ⟨hqne2, hqp, hqdvd, _⟩
      rw [hpow] at hqdvd
      exact hqne2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow hqdvd))
  exact ⟨hbi, hirr, hsink⟩
