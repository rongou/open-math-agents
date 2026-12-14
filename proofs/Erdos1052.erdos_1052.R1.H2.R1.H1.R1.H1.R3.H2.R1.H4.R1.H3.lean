import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H4_R1

private lemma two_mem_pf {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  have hpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  by_contra h2
  have hndvd : ¬ 2 ∣ n := fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hpos.ne'⟩)
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
    rw [add_comm, ← even_iff_two_dvd]
    exact ((hpp.odd_of_ne_two hp2).pow).add_one
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self, padicValNat.eq_zero_of_not_dvd hndvd] at hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : n.primeFactors.card ≤ 1) with hc0 | hc1
  · rw [Finset.card_eq_zero.mp hc0, Finset.prod_empty] at hprod; omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
    rw [hp, Finset.prod_singleton] at hprod hself
    have hpmem : p ∈ n.primeFactors := by simp [hp]
    have hpp := Nat.prime_of_mem_primeFactors hpmem
    have hfac : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors hpmem)
    have hpow : 2 ≤ p ^ n.factorization p :=
      hpp.two_le.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right hpp.pos hfac))
    omega

private lemma abund_cross_card {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
      2 * (2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1)) ∧
    (∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣ (1 + 2 ^ padicValNat 2 n) *
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) ∧
    ((n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 4 = 3)).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 8 = 7)).card ≤
      padicValNat 2 n + 1) := by
  have hpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
  have h2mem := two_mem_pf hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsplit : (1 + 2 ^ padicValNat 2 n) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← hfac2, Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem, hprod]
  refine ⟨?_, ?_, ?_⟩
  · have hq_all : ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) = 2 := by
      have hcongr : ∀ p ∈ n.primeFactors,
          (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
          ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
        intro p hp
        have hpp : (0 : ℚ) < (p : ℚ) ^ n.factorization p := by
          have := (Nat.prime_of_mem_primeFactors hp).pos; positivity
        push_cast; field_simp; ring
      rw [Finset.prod_congr rfl hcongr, Finset.prod_div_distrib]
      have hnum : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = ((2 * n : ℕ) : ℚ) := by
        exact_mod_cast hprod
      have hden : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
        exact_mod_cast hself
      rw [hnum, hden]
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast; field_simp
    rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) h2mem, hfac2] at hq_all
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ padicValNat 2 n := by positivity
    have h2add : (2 : ℚ) ^ padicValNat 2 n + 1 ≠ 0 := by positivity
    have hfac_eq : (1 + (1 : ℚ) / (2 : ℚ) ^ padicValNat 2 n) =
        ((2 : ℚ) ^ padicValNat 2 n + 1) / (2 : ℚ) ^ padicValNat 2 n := by field_simp
    push_cast at hq_all
    rw [hfac_eq] at hq_all
    have hmul : ∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
        2 / (((2 : ℚ) ^ padicValNat 2 n + 1) / (2 : ℚ) ^ padicValNat 2 n) :=
      eq_div_of_mul_eq (div_ne_zero h2add h2pos.ne') (by rw [mul_comm]; exact hq_all)
    rw [hmul]
    field_simp
  · intro q hq
    have hqdvd : q ^ n.factorization q ∣ 2 * n :=
      (Nat.ordProj_dvd n q).trans (dvd_mul_left n 2)
    rw [← hsplit, ← Finset.mul_prod_erase (n.primeFactors.erase 2) (fun r => 1 + r ^ n.factorization r) hq] at hqdvd
    have hrearr : (1 + 2 ^ padicValNat 2 n) *
        ((1 + q ^ n.factorization q) * ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) =
        (1 + q ^ n.factorization q) *
        ((1 + 2 ^ padicValNat 2 n) * ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) := by ring
    rw [hrearr] at hqdvd
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
      rw [add_comm]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact hcop.dvd_of_dvd_mul_left hqdvd
  · have h2dvd : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2mem
    have hvpos : 1 ≤ padicValNat 2 n := by
      rw [← hfac2]; exact (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp h2dvd
    have hndvd_ferm : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
      have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      intro hd; have : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd; omega
    have hv := congrArg (fun m : ℕ => m.factorization 2) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self,
      ← Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem] at hv
    have hodd2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      rw [hfac2]; exact Nat.factorization_eq_zero_of_not_dvd hndvd_ferm
    rw [hodd2, zero_add, hfac2] at hv
    have hbal : padicValNat 2 n + 1 =
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by omega
    rw [hbal, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have key : ∀ k, 2 ^ k ∣ 1 + p ^ n.factorization p → k ≤ (1 + p ^ n.factorization p).factorization 2 :=
      fun k hk => (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hk
    have h1 : 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      have hd2 : 2 ∣ 1 + p ^ n.factorization p := by
        rw [add_comm, ← even_iff_two_dvd]
        exact ((hpp.odd_of_ne_two hp2).pow).add_one
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hd2
    by_cases h4 : n.factorization p = 1 ∧ p % 4 = 3
    · by_cases h8 : n.factorization p = 1 ∧ p % 8 = 7
      · rw [if_pos h4, if_pos h8]
        have hd8 : 2 ^ 3 ∣ 1 + p ^ n.factorization p := by
          rw [h8.1, pow_one]; exact Nat.dvd_of_mod_eq_zero (by norm_num; omega)
        have := key 3 hd8; omega
      · rw [if_pos h4, if_neg h8]
        have hd4 : 2 ^ 2 ∣ 1 + p ^ n.factorization p := by
          rw [h4.1, pow_one]; exact Nat.dvd_of_mod_eq_zero (by norm_num; omega)
        have := key 2 hd4; omega
    · have h8 : ¬ (n.factorization p = 1 ∧ p % 8 = 7) := fun ⟨he, hm⟩ => h4 ⟨he, by omega⟩
      rw [if_neg h4, if_neg h8]
      omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H4_R1.H3 := by
  intro n hn
  intros
  exact abund_cross_card hn
