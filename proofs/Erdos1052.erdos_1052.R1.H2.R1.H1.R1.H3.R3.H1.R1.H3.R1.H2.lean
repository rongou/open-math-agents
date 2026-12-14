import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H1.R1.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H1.R1.H3.R1
-- Credit: @shtorin
-- Uses the merged unitary divisor-sum lemmas sum_udiv_of_isUnitaryPerfect and sum_udiv_eq_prod of
-- reduction Erdos1052.erdos_1052.R1 (credit: adammcarter).

namespace OMA.C2Erdos1052H2

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect h
  rw [← OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne']
  exact hs

theorem two_pow_add_one_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) :
    1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n := by
  have hprod := prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn0⟩
  have hf : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← Finset.mul_prod_erase _ _ h2mem, hf] at hprod
  have hsplit : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
    (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hdvd : 1 + 2 ^ padicValNat 2 n ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    refine ⟨∏ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x), ?_⟩
    rw [pow_succ, mul_comm (2 ^ padicValNat 2 n) 2, mul_assoc, ← hsplit, ← hprod]
  have hodd : Odd (1 + 2 ^ padicValNat 2 n) := by
    rw [add_comm]; exact (Nat.even_pow.mpr ⟨even_two, ha.ne'⟩).add_one
  have hcop : Nat.Coprime (1 + 2 ^ padicValNat 2 n) (2 ^ (padicValNat 2 n + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
  exact hcop.dvd_of_dvd_mul_left hdvd

theorem closure {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∀ q ∈ n.primeFactors.erase 2, ∀ r : ℕ, r.Prime → r ≠ 2 →
      r ∣ 1 + q ^ n.factorization q → r ∈ n.primeFactors.erase 2 ∧ r ≠ q := by
  intro q hq r hr hr2 hdiv
  have hn0 : n ≠ 0 := hn.2.ne'
  have hqmem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have h2n : r ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact hdiv.trans (Finset.dvd_prod_of_mem _ hqmem)
  have hrn : r ∣ n := by
    rcases (Nat.Prime.dvd_mul hr).mp h2n with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h) hr2
    · exact h
  refine ⟨Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩⟩, ?_⟩
  rintro rfl
  have he : 0 < n.factorization r :=
    hr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hqmem)
  have hpow : r ∣ r ^ n.factorization r := dvd_pow_self r he.ne'
  have h1 : r ∣ 1 := (Nat.dvd_add_right hpow).mp (by rwa [add_comm] at hdiv)
  exact hr.one_lt.ne' (Nat.dvd_one.mp h1)

end OMA.C2Erdos1052H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H3_R1.H2 := by
  intro n hn S _ _ _ ha _ _ _ _ _ _ _
  refine ⟨OMA.C2Erdos1052H2.two_pow_add_one_dvd hn (by omega), ?_, OMA.C2Erdos1052H2.closure hn⟩
  congr 1
