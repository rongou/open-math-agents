import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R3

/-!
# Proof of Subbarao-Warren `p ≡ 3 (mod 4)` simple-prime surplus inequality
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R3.H2 := by
  intro n hn S hS
  dsimp only
  set P := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∉ S) with hP_def
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hpos.ne'
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn0] at hsum
  have hval : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
    have h1 := congrArg (fun m => m.factorization 2) hsum
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, add_comm] at h1
    exact h1
  have hS_sub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpp, _, hp2⟩ := (hS p).mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2, hn0⟩
  have hP_sub : P ⊆ n.primeFactors := Finset.filter_subset _ _
  have hdisj : Disjoint P S :=
    Finset.disjoint_left.mpr fun p hp => (Finset.mem_filter.mp hp).2.2
  have hle_total :
      (∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2) +
        (∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2) ≤
      n.factorization 2 + 1 := by
    rw [← hval, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset hP_sub hS_sub)
  have hS_le : S.card ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpp, hp2, _⟩ := (hS p).mp hp
    have hp_odd : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with rfl | h
      · exact absurd rfl hp2
      · exact h
    have hpow_odd : p ^ n.factorization p % 2 = 1 := by
      rw [Nat.pow_mod, hp_odd, one_pow]
      rfl
    have h2dvd : 2 ∣ 1 + p ^ n.factorization p := by omega
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2dvd
  have hP_le :
      (P.filter (fun p => p % 4 = 3)).card + P.card ≤
      ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 := by
    have hcard_eq :
        (P.filter (fun p => p % 4 = 3)).card + P.card =
        ∑ p ∈ P, ((if p % 4 = 3 then 1 else 0) + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, ← Finset.card_eq_sum_ones]
    rw [hcard_eq]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpmem, hp2, hpnotS⟩ := Finset.mem_filter.mp hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hpmem
    have hnp2 : ¬ p ^ 2 ∣ n := fun h2 => hpnotS ((hS p).mpr ⟨hpp, hp2, h2⟩)
    have hfac1 : n.factorization p = 1 := by
      have hge1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn0).mp hpd
      have hlt2 : ¬ 2 ≤ n.factorization p := mt (hpp.pow_dvd_iff_le_factorization hn0).mpr hnp2
      omega
    rw [hfac1, pow_one]
    have hp_odd : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with rfl | h
      · exact absurd rfl hp2
      · exact h
    split_ifs with hmod4
    · have h4dvd : 2 ^ 2 ∣ 1 + p := by omega
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4dvd
    · have h2dvd : 2 ∣ 1 + p := by omega
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2dvd
  omega
