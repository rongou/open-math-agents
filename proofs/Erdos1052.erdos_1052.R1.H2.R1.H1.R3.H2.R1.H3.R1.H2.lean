import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1_H3_R1

/-! Direct proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R1.H3.R1.H2 (nonemptiness of S,
embedding of Fermat prime factors into P, and tightened cardinality bound S.card <= a).
Credit: @tsik2011-dev -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1_H3_R1.H2 := by
  intro n hn hnsq S hS hsimp P ha1 hcnt hodd
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfac2 : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  have h2a_dvd : 2 ^ padicValNat 2 n ∣ n :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr (le_of_eq hfac2.symm)
  have hdiv_dvd : n / 2 ^ padicValNat 2 n ∣ n := Nat.div_dvd_of_dvd h2a_dvd
  have hSne : S.Nonempty := by
    by_contra hSno
    apply hnsq
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp => ?_
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨c, hc⟩ := hpp
      have hmul : 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n :=
        Nat.mul_div_cancel' h2a_dvd
      have h2succ : 2 ^ (padicValNat 2 n + 1) ∣ n := by
        refine ⟨2 * c, ?_⟩
        conv_lhs => rw [← hmul, hc]
        rw [pow_succ]
        ring
      have hle : padicValNat 2 n + 1 ≤ n.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h2succ
      omega
    have hpsq_div : p ^ 2 ∣ n / 2 ^ padicValNat 2 n := by
      simpa [sq] using hpp
    have hpS : p ∈ S := (hS p).mpr ⟨hp, hp_ne2, hpsq_div.trans hdiv_dvd⟩
    exact hSno ⟨p, hpS⟩
  have hsubP : (2 ^ padicValNat 2 n + 1).primeFactors ⊆ P := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ 2 ^ padicValNat 2 n + 1 := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨c, hc⟩ := dvd_pow_self 2 (by omega : padicValNat 2 n ≠ 0)
      obtain ⟨d, hd⟩ := hpd
      omega
    have hpn : p ∣ n := hpd.trans (hodd.trans hdiv_dvd)
    have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn0⟩
    exact Finset.mem_filter.mpr ⟨hpmem, hp_ne2, hsimp p hpp hpd⟩
  have hcard_sub : (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ P.card :=
    Finset.card_le_card hsubP
  have hgt1 : 1 < 2 ^ padicValNat 2 n + 1 := by
    have h1 : 1 ≤ 2 ^ (padicValNat 2 n - 1) :=
      Nat.one_le_pow (padicValNat 2 n - 1) 2 (by decide)
    have h2 : 2 ^ padicValNat 2 n = 2 ^ (padicValNat 2 n - 1) * 2 := by
      conv_lhs => rw [show padicValNat 2 n = (padicValNat 2 n - 1) + 1 by omega, pow_add, pow_one]
    omega
  have hFne : (2 ^ padicValNat 2 n + 1).primeFactors.Nonempty :=
    Nat.nonempty_primeFactors.mpr hgt1
  have hF1 : 1 ≤ (2 ^ padicValNat 2 n + 1).primeFactors.card := Finset.card_pos.mpr hFne
  exact ⟨hSne, hsubP, by omega⟩
