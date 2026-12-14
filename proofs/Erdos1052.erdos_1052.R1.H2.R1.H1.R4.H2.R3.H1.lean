import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1

-- Parity argument adapted from the R1.H2.R3 reduction by @DPS0340.
private theorem one_le_padicValNat_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  by_contra hlt
  have ha0 : padicValNat 2 n = 0 := by omega
  have hpos : 0 < n := h.2
  have hn0 : n ≠ 0 := hpos.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnot2 : ¬ 2 ∣ n := by
    rcases (padicValNat.eq_zero_iff (p := 2) (n := n)).mp ha0 with h21 | h0 | hnd
    · norm_num at h21
    · exact absurd h0 hn0
    · exact hnd
  have h2notmem : 2 ∉ n.primeFactors := fun hm => hnot2 (Nat.dvd_of_mem_primeFactors hm)
  have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    rintro hp rfl
    exact h2notmem hp
  have hcard : n.primeFactors.card ≤ 1 := by
    have hc := card_odd_primeFactors_le h
    rw [hfilt, ha0] at hc
    exact hc
  have hbal := prod_eq_two_mul h
  interval_cases hkc : n.primeFactors.card
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hkc
    rw [hemp, Finset.prod_empty] at hbal
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hkc
    have hself := prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hbal hself
    have hn1 : n = 1 := by omega
    subst hn1
    simp at hkc

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3.H1 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have ha1 := one_le_padicValNat_two hn
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hbal
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hbal, add_comm]
    exact dvd_mul_right _ _
  have hodd : Odd (2 ^ padicValNat 2 n + 1) :=
    Even.add_one ((Nat.even_pow' (by omega)).mpr even_two)
  refine ⟨ha1, ?_⟩
  have hc := (Nat.coprime_two_left.mpr hodd).symm
  have hn' := hc.dvd_of_dvd_mul_left hdvd
  apply (hc.pow_right (padicValNat 2 n)).dvd_of_dvd_mul_left
  rwa [Nat.mul_div_cancel' (pow_padicValNat_dvd (p := 2) (n := n))]
