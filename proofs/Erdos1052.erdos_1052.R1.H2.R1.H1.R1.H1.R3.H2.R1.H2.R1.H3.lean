import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1

/-! Product and valuation bounds for the odd prime factors of a unitary perfect number. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace OMA.OddPrimeEstimates

lemma residue_bound {p : ℕ} (hp : Odd p) (e : ℕ) :
    1 + (if e = 1 ∧ p % 4 = 3 then 1 else 0) +
        (if e = 1 ∧ p % 8 = 7 then 1 else 0) ≤ (1 + p).factorization 2 := by
  have hn : 1 + p ≠ 0 := by omega
  by_cases h8 : e = 1 ∧ p % 8 = 7
  · have hd : 2 ^ 3 ∣ 1 + p := by change 8 ∣ 1 + p; omega
    have hv := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hd
    split_ifs <;> omega
  · by_cases h4 : e = 1 ∧ p % 4 = 3
    · have hd : 2 ^ 2 ∣ 1 + p := by change 4 ∣ 1 + p; omega
      have hv := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hd
      simpa only [if_pos h4, if_neg h8, Nat.add_zero] using hv
    · obtain ⟨k, hk⟩ := hp
      have hd : 2 ^ 1 ∣ 1 + p := by change 2 ∣ 1 + p; omega
      have hv := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hd
      simpa [h4, h8] using hv

end OMA.OddPrimeEstimates

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1.H3 := by
  intro n hn honly3 h42 _ _ _ _ _ _ _ hsum
  let s := n.primeFactors.erase 2
  let a := padicValNat 2 n
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have heuler := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hn.2.ne'
  rw [← Finset.mul_prod_erase _ _ h2] at heuler hself
  simp only [Nat.factorization_def n Nat.prime_two] at heuler hself
  change (1 + 2 ^ a) * (∏ p ∈ s, (1 + p ^ n.factorization p)) = 2 * n at heuler
  change 2 ^ a * (∏ p ∈ s, p ^ n.factorization p) = n at hself
  refine ⟨?_, ?_, ?_⟩
  · have hE : (1 + (2 : ℚ) ^ a) * (∏ p ∈ s, (1 + (p : ℚ) ^ n.factorization p)) =
        2 * (n : ℚ) := by exact_mod_cast heuler
    have hN : (2 : ℚ) ^ a * (∏ p ∈ s, (p : ℚ) ^ n.factorization p) =
        (n : ℚ) := by exact_mod_cast hself
    have hp0 (p : ℕ) (hp : p ∈ s) : (p : ℚ) ^ n.factorization p ≠ 0 := by
      have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      exact pow_ne_zero _ (by exact_mod_cast hprime.ne_zero)
    calc
      _ = (∏ p ∈ s, (1 + (p : ℚ) ^ n.factorization p)) /
          (∏ p ∈ s, (p : ℚ) ^ n.factorization p) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        field_simp [hp0 p hp]
        ring
      _ = 2 * (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) := by
        apply (div_eq_div_iff (Finset.prod_ne_zero_iff.mpr hp0) (by positivity)).mpr
        linear_combination hE - 2 * hN
  · intro q hq
    have hd : q ^ n.factorization q ∣ 2 * n :=
      dvd_mul_of_dvd_right (Nat.ordProj_dvd n q) 2
    rw [← heuler, ← Finset.mul_prod_erase s _ hq, mul_left_comm] at hd
    have hc : (q ^ n.factorization q).Coprime (1 + q ^ n.factorization q) := by simp
    exact hc.dvd_of_dvd_mul_left hd
  · have h3dvd : 3 ∣ n :=
      (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((honly3 3).mpr rfl).2.2
    have h3 : 3 ∈ s := Finset.mem_erase.mpr
      ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn.2.ne'⟩⟩
    let weight (p : ℕ) := 1 + (if n.factorization p = 1 ∧ p % 4 = 3 then 1 else 0) +
      (if n.factorization p = 1 ∧ p % 8 = 7 then 1 else 0)
    have hw3 : weight 3 = 1 := by
      have he : n.factorization 3 ≠ 1 := by omega
      simp [weight, he]
    have hbound : ∑ p ∈ s.erase 3, weight p ≤ ∑ p ∈ s.erase 3, (1 + p).factorization 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hps : p ∈ s := Finset.mem_of_mem_erase hp
      have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hps)
      exact OMA.OddPrimeEstimates.residue_bound
        (hprime.odd_of_ne_two (Finset.ne_of_mem_erase hps)) _
    calc
      _ = ∑ p ∈ s, weight p := by simp [weight, s, Finset.sum_add_distrib]
      _ = weight 3 + ∑ p ∈ s.erase 3, weight p := (Finset.add_sum_erase s weight h3).symm
      _ ≤ padicValNat 2 n + 1 := by
        change padicValNat 2 n = ∑ p ∈ s.erase 3, (1 + p).factorization 2 at hsum
        omega
