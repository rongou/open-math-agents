import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H1_R1

theorem OMA.aux_prod_all (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

theorem OMA.aux_main : ∀ n a : ℕ, n ≠ 0 → a ∣ 2 * n →
    (¬ a ∣ 2 * ∏ r ∈ n.primeFactors.filter (fun r => r = 2 ∨ 2 ≤ n.factorization r),
      r ^ n.factorization r) →
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = 1 ∧ p ∣ a := by
  intro n a hn ha hna
  by_contra hcon
  apply hna
  have hsplit := Finset.prod_filter_mul_prod_filter_not n.primeFactors
    (fun r => r = 2 ∨ 2 ≤ n.factorization r) (fun r => r ^ n.factorization r)
  rw [OMA.aux_prod_all n hn] at hsplit
  have hcop : Nat.Coprime a (∏ r ∈ n.primeFactors.filter
      (fun r => ¬ (r = 2 ∨ 2 ≤ n.factorization r)), r ^ n.factorization r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨hrm, hrn⟩ := hr
    have hr2 : r ≠ 2 := fun e => hrn (Or.inl e)
    have hrf : ¬ 2 ≤ n.factorization r := fun e => hrn (Or.inr e)
    have hrp := Nat.prime_of_mem_primeFactors hrm
    have hpos : 0 < n.factorization r :=
      hrp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hrm)
    have hf1 : n.factorization r = 1 := by omega
    have hnd : ¬ r ∣ a := fun hd => hcon ⟨r, hrm, hr2, hf1, hd⟩
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hrp).mpr hnd).symm
  have h2 : a ∣ (2 * ∏ r ∈ n.primeFactors.filter (fun r => r = 2 ∨ 2 ≤ n.factorization r),
      r ^ n.factorization r) * ∏ r ∈ n.primeFactors.filter
      (fun r => ¬ (r = 2 ∨ 2 ≤ n.factorization r)), r ^ n.factorization r := by
    rw [mul_assoc, hsplit]; exact ha
  exact hcop.dvd_of_dvd_mul_right h2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H1_R1.H1 := OMA.aux_main
