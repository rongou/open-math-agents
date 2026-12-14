import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R2_H1_R1

namespace OMA_aux1052

lemma mem_of_dvd {m : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (he : (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (m + 1) * (∏ p ∈ S, p))
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ (2 ^ m + 1) * (∏ p ∈ S, (p + 1))) : q ∈ S := by
  rw [he] at hd
  have hcop : Nat.Coprime q (2 ^ (m + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)
  have h2 := hcop.dvd_of_dvd_mul_left hd
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp h2
  have := (Nat.prime_dvd_prime_iff_eq hq (hS p hp).1).mp hqp
  rw [this]; exact hp

lemma not_sq_dvd {m : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (he : (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (m + 1) * (∏ p ∈ S, p))
    {q : ℕ} (hq : q ∈ S)
    (hd : q ^ 2 ∣ (2 ^ m + 1) * (∏ p ∈ S, (p + 1))) : False := by
  obtain ⟨hqp, hq2⟩ := hS q hq
  rw [he] at hd
  have hcop : Nat.Coprime (q ^ 2) (2 ^ (m + 1)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2)
  have h2 := hcop.dvd_of_dvd_mul_left hd
  have hprod : q * ∏ p ∈ S.erase q, p = ∏ p ∈ S, p := Finset.mul_prod_erase S (fun p => p) hq
  rw [← hprod, pow_two] at h2
  have h3 : q ∣ ∏ p ∈ S.erase q, p := Nat.dvd_of_mul_dvd_mul_left hqp.pos h2
  obtain ⟨p, hp, hqp'⟩ := (Prime.dvd_finset_prod_iff hqp.prime _).mp h3
  have hpS := Finset.mem_erase.mp hp
  have := (Nat.prime_dvd_prime_iff_eq hqp (hS p hpS.2).1).mp hqp'
  exact hpS.1 this.symm

lemma sub_dvd {m : ℕ} {S T : Finset ℕ} (hT : T ⊆ S) :
    (2 ^ m + 1) * ∏ p ∈ T, (p + 1) ∣ (2 ^ m + 1) * ∏ p ∈ S, (p + 1) :=
  Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ hT)

end OMA_aux1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R2_H1_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R2_H1_R1.H2
  intro m S h7 h10 hS he
  interval_cases m
  · have h43 : 43 ∈ S := OMA_aux1052.mem_of_dvd hS he (by norm_num) (by norm_num)
      (Dvd.dvd.mul_right (by norm_num) _)
    have h3 : 3 ∈ S := OMA_aux1052.mem_of_dvd hS he (by norm_num) (by norm_num)
      (Dvd.dvd.mul_right (by norm_num) _)
    have h11 : 11 ∈ S := OMA_aux1052.mem_of_dvd hS he (by norm_num) (by norm_num)
      ((show 11 ∣ (2 ^ 7 + 1) * ∏ p ∈ ({43} : Finset ℕ), (p + 1) by
          rw [Finset.prod_singleton]; norm_num).trans
        (OMA_aux1052.sub_dvd (Finset.singleton_subset_iff.mpr h43)))
    exact OMA_aux1052.not_sq_dvd hS he h3
      ((show 3 ^ 2 ∣ (2 ^ 7 + 1) * ∏ p ∈ ({11, 43} : Finset ℕ), (p + 1) by
          rw [Finset.prod_pair (by norm_num)]; norm_num).trans
        (OMA_aux1052.sub_dvd (by simp [Finset.insert_subset_iff, h11, h43])))
  · have h257 : 257 ∈ S := OMA_aux1052.mem_of_dvd hS he (by norm_num) (by norm_num)
      (Dvd.dvd.mul_right (by norm_num) _)
    have h43 : 43 ∈ S := OMA_aux1052.mem_of_dvd hS he (by norm_num) (by norm_num)
      ((show 43 ∣ (2 ^ 8 + 1) * ∏ p ∈ ({257} : Finset ℕ), (p + 1) by
          rw [Finset.prod_singleton]; norm_num).trans
        (OMA_aux1052.sub_dvd (Finset.singleton_subset_iff.mpr h257)))
    have h3 : 3 ∈ S := OMA_aux1052.mem_of_dvd hS he (by norm_num) (by norm_num)
      ((show 3 ∣ (2 ^ 8 + 1) * ∏ p ∈ ({257} : Finset ℕ), (p + 1) by
          rw [Finset.prod_singleton]; norm_num).trans
        (OMA_aux1052.sub_dvd (Finset.singleton_subset_iff.mpr h257)))
    have h11 : 11 ∈ S := OMA_aux1052.mem_of_dvd hS he (by norm_num) (by norm_num)
      ((show 11 ∣ (2 ^ 8 + 1) * ∏ p ∈ ({43, 257} : Finset ℕ), (p + 1) by
          rw [Finset.prod_pair (by norm_num)]; norm_num).trans
        (OMA_aux1052.sub_dvd (by simp [Finset.insert_subset_iff, h43, h257])))
    exact OMA_aux1052.not_sq_dvd hS he h3
      ((show 3 ^ 2 ∣ (2 ^ 8 + 1) * ∏ p ∈ ({11, 43, 257} : Finset ℕ), (p + 1) by
          rw [Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num)]; norm_num).trans
        (OMA_aux1052.sub_dvd (by simp [Finset.insert_subset_iff, h11, h43, h257])))
  · have h3 : 3 ∈ S := OMA_aux1052.mem_of_dvd hS he (by norm_num) (by norm_num)
      (Dvd.dvd.mul_right (by norm_num) _)
    exact OMA_aux1052.not_sq_dvd hS he h3 (Dvd.dvd.mul_right (by norm_num) _)
