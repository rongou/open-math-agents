import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H2_R2_H2_R1

theorem oma_aux_capacity (c a : ℕ) (S F : Finset ℕ) (r : ℕ) (hc : 0 < c) (hr : r.Prime)
    (hr2 : r ≠ 2) (hS : ∀ p ∈ S, p.Prime)
    (hdiv : (∏ p ∈ S, (1+p)) ∣ 2*(2^a*c)*(∏ p ∈ S, p))
    (hFS : F ⊆ S) (hF : ∀ p ∈ F, r ∣ 1+p) : F.card ≤ c + 1 := by
  have h1 : r ^ F.card ∣ ∏ p ∈ S, (1+p) := by
    have h0 := Finset.prod_dvd_prod_of_dvd (s := F) (fun _ => r) (fun p => 1+p) hF
    rw [Finset.prod_const] at h0
    exact h0.trans (Finset.prod_dvd_prod_of_subset _ _ _ hFS)
  have h2 : (∏ p ∈ S, p) ∣ r * ∏ p ∈ S.erase r, p := by
    by_cases hrS : r ∈ S
    · exact dvd_of_eq (Finset.mul_prod_erase S (fun p => p) hrS).symm
    · rw [Finset.erase_eq_of_notMem hrS]
      exact dvd_mul_left _ _
  have h3 : r ^ F.card ∣ 2^(a+1) * (c * r * ∏ p ∈ S.erase r, p) := by
    have h := h1.trans (hdiv.trans (mul_dvd_mul_left (2*(2^a*c)) h2))
    have e : 2*(2^a*c) * (r * ∏ p ∈ S.erase r, p)
        = 2^(a+1) * (c * r * ∏ p ∈ S.erase r, p) := by
      ring
    rwa [e] at h
  have hcop2 : Nat.Coprime (r ^ F.card) (2^(a+1)) :=
    Nat.Coprime.pow F.card (a+1) ((Nat.coprime_primes hr Nat.prime_two).mpr hr2)
  have h4 : r ^ F.card ∣ c * r * ∏ p ∈ S.erase r, p := hcop2.dvd_of_dvd_mul_left h3
  have hcop3 : Nat.Coprime (r ^ F.card) (∏ p ∈ S.erase r, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro p hp
    exact (Nat.coprime_primes hr (hS p (Finset.mem_of_mem_erase hp))).mpr
      (Finset.ne_of_mem_erase hp).symm
  have h5 : r ^ F.card ∣ c * r := hcop3.dvd_of_dvd_mul_right h4
  rcases Nat.eq_zero_or_pos F.card with h0 | hpos
  · omega
  · obtain ⟨j, hj⟩ : ∃ j, F.card = j + 1 := ⟨F.card - 1, by omega⟩
    rw [hj, pow_succ] at h5
    have h6 : r ^ j ∣ c := Nat.dvd_of_mul_dvd_mul_right hr.pos h5
    have h7 : r ^ j ≤ c := Nat.le_of_dvd hc h6
    have h8 : j < r ^ j := Nat.lt_pow_self hr.one_lt
    have h9 : j < c := lt_of_lt_of_le h8 h7
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H2_R2_H2_R1.H3 := by
  intro c a S r hc hr hr2 hS hdiv
  exact oma_aux_capacity c a S _ r hc hr hr2 hS hdiv (Finset.filter_subset _ _)
    (fun p hp => (Finset.mem_filter.mp hp).2)
