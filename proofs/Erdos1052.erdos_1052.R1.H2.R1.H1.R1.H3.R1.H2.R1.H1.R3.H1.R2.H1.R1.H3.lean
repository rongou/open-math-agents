import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R2_H1_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R2_H1_R1.H3 states the same proposition as OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R3.H3,
-- solved in proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4.H2.R3.H3.lean (LTS a6d343a). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4.H2.R3.H3.lean (via LTS Wiki)

private lemma four_dvd_one_add_pow_of_mod4 {p e : ℕ} (hp : p % 4 = 3) (he : Odd e) :
    4 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hmod : (1 + p ^ (2 * k + 1)) % 4 = 0 := by
    have hsq : p ^ 2 % 4 = 1 := by rw [pow_two, Nat.mul_mod, hp]
    have hpow : p ^ (2 * k + 1) % 4 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, Nat.one_mod, one_mul,
        Nat.mod_mod, hp]
    omega
  exact Nat.dvd_of_mod_eq_zero hmod

private lemma three_dvd_one_add_pow_of_mod3 {p e : ℕ} (hp : p % 3 = 2) (he : Odd e) :
    3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hmod : (1 + p ^ (2 * k + 1)) % 3 = 0 := by
    have hsq : p ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp]
    have hpow : p ^ (2 * k + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, Nat.one_mod, one_mul,
        Nat.mod_mod, hp]
    omega
  exact Nat.dvd_of_mod_eq_zero hmod

private lemma pow_prime_ge_of_not_mod4_odd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (he : 0 < e) (hno : ¬ (p % 4 = 3 ∧ Odd e)) : 9 ≤ p ^ e := by
  by_cases hp3 : p = 3
  · subst hp3
    have he2 : 2 ≤ e := by
      rcases Nat.even_or_odd e with ⟨k, hk⟩ | hodd
      · omega
      · exfalso; exact hno ⟨by norm_num, hodd⟩
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) he2
  · by_cases hp7 : p = 7
    · subst hp7
      have he2 : 2 ≤ e := by
        rcases Nat.even_or_odd e with ⟨k, hk⟩ | hodd
        · omega
        · exfalso; exact hno ⟨by norm_num, hodd⟩
      calc 9 ≤ 7 ^ 2 := by norm_num
        _ ≤ 7 ^ e := Nat.pow_le_pow_right (by norm_num) he2
    · have hp11 : 11 ≤ p := by
        have hge2 := hp.two_le
        by_contra hlt
        have hlt11 : p < 11 := by omega
        interval_cases p
        · exact hp2 rfl
        · exact hp3 rfl
        · exact absurd hp (by decide)
        · exact hp5 rfl
        · exact absurd hp (by decide)
        · exact hp7 rfl
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
      calc 9 ≤ p := by omega
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he

private lemma pow_prime_ne_nine_ge_thirteen {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (he : 0 < e) (hno : ¬ (p % 4 = 3 ∧ Odd e)) (hne9 : p ^ e ≠ 9) : 13 ≤ p ^ e := by
  by_cases hp3 : p = 3
  · subst hp3
    have he3 : 3 ≤ e := by
      rcases Nat.even_or_odd e with ⟨k, hk⟩ | hodd
      · by_contra hlt
        have he2 : e = 2 := by omega
        subst he2; exact hne9 (by norm_num)
      · exfalso; exact hno ⟨by norm_num, hodd⟩
    calc 13 ≤ 3 ^ 3 := by norm_num
      _ ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) he3
  · by_cases hp7 : p = 7
    · subst hp7
      have he2 : 2 ≤ e := by
        rcases Nat.even_or_odd e with ⟨k, hk⟩ | hodd
        · omega
        · exfalso; exact hno ⟨by norm_num, hodd⟩
      calc 13 ≤ 7 ^ 2 := by norm_num
        _ ≤ 7 ^ e := Nat.pow_le_pow_right (by norm_num) he2
    · by_cases hp11 : p = 11
      · subst hp11
        have he2 : 2 ≤ e := by
          rcases Nat.even_or_odd e with ⟨k, hk⟩ | hodd
          · omega
          · exfalso; exact hno ⟨by norm_num, hodd⟩
        calc 13 ≤ 11 ^ 2 := by norm_num
          _ ≤ 11 ^ e := Nat.pow_le_pow_right (by norm_num) he2
      · have hp13 : 13 ≤ p := by
          have hge2 := hp.two_le
          by_contra hlt
          have hlt13 : p < 13 := by omega
          interval_cases p
          · exact hp2 rfl
          · exact hp3 rfl
          · exact absurd hp (by decide)
          · exact hp5 rfl
          · exact absurd hp (by decide)
          · exact hp7 rfl
          · exact absurd hp (by decide)
          · exact absurd hp (by decide)
          · exact absurd hp (by decide)
          · exact hp11 rfl
          · exact absurd hp (by decide)
        calc 13 ≤ p := hp13
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he

private lemma eq_9_5_of_prod {A B : ℕ} (hA : 9 ≤ A) (hB : 5 ≤ B)
    (heq : 3 * ((1 + A) * (1 + B)) = 4 * (A * B)) : A = 9 ∧ B = 5 := by
  constructor <;> nlinarith

private lemma eq_5_3_of_prod {A B : ℕ} (hA : 5 ≤ A) (hB : 3 ≤ B)
    (heq : 5 * ((1 + A) * (1 + B)) = 8 * (A * B)) : A = 5 ∧ B = 3 := by
  constructor <;> nlinarith

private lemma no_sol_3odd {A Q R : ℕ} (hA : 5 ≤ A) (hQ : 9 ≤ Q) (hR : 9 ≤ R)
    (h13 : 13 ≤ Q ∨ 13 ≤ R)
    (heq : 5 * ((1 + A) * ((1 + Q) * (1 + R))) = 8 * (A * (Q * R))) : False := by
  have hA6 : 5 * (1 + A) ≤ 6 * A := by omega
  have hQR : 117 * ((1 + Q) * (1 + R)) ≤ 140 * (Q * R) := by
    rcases h13 with hQ13 | hR13 <;> nlinarith
  have hbound : 117 * (5 * ((1 + A) * ((1 + Q) * (1 + R)))) ≤ (6 * A) * (140 * (Q * R)) := by
    have h1 : 117 * (5 * ((1 + A) * ((1 + Q) * (1 + R)))) =
        (5 * (1 + A)) * (117 * ((1 + Q) * (1 + R))) := by ring
    rw [h1]
    exact Nat.mul_le_mul hA6 hQR
  have hpos : 0 < A * (Q * R) := by positivity
  linarith [hbound, heq]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R2_H1_R1.H3 := by
  classical
  intro n hn hprod h2mem hdvd_ord hsum2
  have hpos : 0 < n := hn.2
  have h2dvd : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2mem
  have hv2_pos : 0 < n.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hpos.ne' h2dvd
  have hsplit : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem, hprod]
  have hmod4 : (n.primeFactors.erase 2).card +
      (n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1 := by
    let F := n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))
    have hFsub : F ⊆ n.primeFactors.erase 2 := by
      intro p hp
      obtain ⟨hpn, hpm, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_erase.mpr ⟨by omega, hpn⟩
    have hterm : ∀ p ∈ n.primeFactors.erase 2,
        (1 + if p ∈ F then 1 else 0) ≤ (1 + p ^ n.factorization p).factorization 2 := by
      intro p hp
      obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
      have hp_prime := Nat.prime_of_mem_primeFactors hpn
      have h2d : 2 ∣ 1 + p ^ n.factorization p :=
        even_iff_two_dvd.mp (Odd.add_odd odd_one (hp_prime.odd_of_ne_two hp2).pow)
      split_ifs with hpF
      · obtain ⟨_, hpm, hodd⟩ := Finset.mem_filter.mp hpF
        have h4d : 2 ^ 2 ∣ 1 + p ^ n.factorization p := by
          simpa using four_dvd_one_add_pow_of_mod4 hpm hodd
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4d
      · have h1d : 2 ^ 1 ∣ 1 + p ^ n.factorization p := by simpa using h2d
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h1d
    have hle := Finset.sum_le_sum hterm
    have hsum_ite : ∑ p ∈ n.primeFactors.erase 2, (if p ∈ F then (1 : ℕ) else 0) = F.card := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hFsub,
        Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hsum_ite, hsum2] at hle
    exact hle
  have hmod3 : (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 := by
    let G := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    have hfac3 := congrArg (fun m => m.factorization 3) hprod
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2), zero_add] at hfac3
    calc G.card = ∑ _p ∈ G, 1 := by simp
      _ ≤ ∑ p ∈ G, (1 + p ^ n.factorization p).factorization 3 := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨_, hpm, hodd⟩ := Finset.mem_filter.mp hp
          have h3d : 3 ^ 1 ∣ 1 + p ^ n.factorization p := by
            simpa using three_dvd_one_add_pow_of_mod3 hpm hodd
          exact (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp h3d
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = n.factorization 3 := hfac3
  have hsmall : n.factorization 2 ≤ 2 → n = 6 ∨ n = 60 ∨ n = 90 := by
    intro hv2_le
    have hfac_n : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hpos.ne'
    have hodd_prod : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n := by
      rw [Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem, hfac_n]
    have hdvd_n : (1 + 2 ^ n.factorization 2) ∣ n := dvd_trans hdvd_ord (Nat.ordCompl_dvd n 2)
    have hv2_cases : n.factorization 2 = 1 ∨ n.factorization 2 = 2 := by omega
    rcases hv2_cases with hv1 | hv2
    · have h3mem : 3 ∈ n.primeFactors.erase 2 := by
        refine Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ?_, hpos.ne'⟩⟩
        simpa [hv1] using hdvd_n
      have hcard_le2 : (n.primeFactors.erase 2).card ≤ 2 := by omega
      have hcard_pos : 1 ≤ (n.primeFactors.erase 2).card := Finset.card_pos.mpr ⟨3, h3mem⟩
      have hcard_cases : (n.primeFactors.erase 2).card = 1 ∨ (n.primeFactors.erase 2).card = 2 := by omega
      rcases hcard_cases with hc1 | hc2
      · have heq3 : n.primeFactors.erase 2 = {3} := by
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc1
          have : 3 = q := Finset.mem_singleton.mp (hq ▸ h3mem)
          rw [hq, ← this]
        rw [heq3, Finset.prod_singleton, hv1] at hsplit hodd_prod
        norm_num at hsplit hodd_prod
        have h3eq : 3 ^ n.factorization 3 = 3 := by linarith [hsplit, hodd_prod]
        left; linarith [hodd_prod, h3eq]
      · have hsub1 : ((n.primeFactors.erase 2).erase 3).card = 1 := by
          rw [Finset.card_erase_of_mem h3mem, hc2]
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hsub1
        have hq_mem : q ∈ (n.primeFactors.erase 2).erase 3 := hq_eq ▸ Finset.mem_singleton_self q
        obtain ⟨hq3, hq_er2⟩ := Finset.mem_erase.mp hq_mem
        obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hq_er2
        have hq_prime := Nat.prime_of_mem_primeFactors hqn
        have hq_ge5 : 5 ≤ q := by
          have := hq_prime.two_le
          by_contra hlt
          have hlt5 : q < 5 := by omega
          interval_cases q
          · exact hq2 rfl
          · exact hq3 rfl
          · exact absurd hq_prime (by decide)
        have hq_pos : 0 < n.factorization q :=
          Nat.Prime.factorization_pos_of_dvd hq_prime hpos.ne' (Nat.dvd_of_mem_primeFactors hqn)
        have hqf_ge5 : 5 ≤ q ^ n.factorization q :=
          le_trans hq_ge5 (by simpa using Nat.pow_le_pow_right hq_prime.pos hq_pos)
        have h3_not_odd : ¬ Odd (n.factorization 3) := by
          intro hodd3
          have h3F : 3 ∈ n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p)) :=
            Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp h3mem).2, by norm_num, hodd3⟩
          have hposF : 1 ≤ (n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card :=
            Finset.card_pos.mpr ⟨3, h3F⟩
          omega
        have h3_pos : 0 < n.factorization 3 :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_three hpos.ne'
            (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp h3mem).2)
        have h3_ge2 : 2 ≤ n.factorization 3 := by
          rcases Nat.even_or_odd (n.factorization 3) with ⟨k, hk⟩ | hodd
          · omega
          · exact absurd hodd h3_not_odd
        have h3e_ge9 : 9 ≤ 3 ^ n.factorization 3 :=
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by norm_num) h3_ge2
        have her2_eq : n.primeFactors.erase 2 = insert 3 {q} := by
          rw [← hq_eq, Finset.insert_erase h3mem]
        have h3neq : (3 : ℕ) ∉ ({q} : Finset ℕ) := by simp [Ne.symm hq3]
        rw [her2_eq, Finset.prod_insert h3neq, Finset.prod_singleton, hv1] at hsplit hodd_prod
        norm_num at hsplit hodd_prod
        set A := 3 ^ n.factorization 3
        set B := q ^ n.factorization q
        have heq1 : 3 * ((1 + A) * (1 + B)) = 4 * (A * B) := by linarith [hsplit, hodd_prod]
        obtain ⟨hA9, hB5⟩ := eq_9_5_of_prod h3e_ge9 hqf_ge5 heq1
        right; right; rw [← hodd_prod, hA9, hB5]; norm_num
    · have h5mem : 5 ∈ n.primeFactors.erase 2 := by
        refine Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨Nat.prime_five, ?_, hpos.ne'⟩⟩
        simpa [hv2] using hdvd_n
      have hcard_le3 : (n.primeFactors.erase 2).card ≤ 3 := by omega
      have hcard_pos : 1 ≤ (n.primeFactors.erase 2).card := Finset.card_pos.mpr ⟨5, h5mem⟩
      have h5_pos : 0 < n.factorization 5 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_five hpos.ne'
          (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp h5mem).2)
      have h5e_ge5 : 5 ≤ 5 ^ n.factorization 5 := by
        simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) h5_pos
      have hcard_cases : (n.primeFactors.erase 2).card = 1 ∨
          (n.primeFactors.erase 2).card = 2 ∨ (n.primeFactors.erase 2).card = 3 := by omega
      rcases hcard_cases with hc1 | hc2 | hc3
      · have heq5 : n.primeFactors.erase 2 = {5} := by
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc1
          have : 5 = q := Finset.mem_singleton.mp (hq ▸ h5mem)
          rw [hq, ← this]
        rw [heq5, Finset.prod_singleton, hv2] at hsplit hodd_prod
        norm_num at hsplit hodd_prod
        exfalso; linarith [hsplit, hodd_prod, h5e_ge5]
      · have hsub1 : ((n.primeFactors.erase 2).erase 5).card = 1 := by
          rw [Finset.card_erase_of_mem h5mem, hc2]
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hsub1
        have hq_mem : q ∈ (n.primeFactors.erase 2).erase 5 := hq_eq ▸ Finset.mem_singleton_self q
        obtain ⟨hq5, hq_er2⟩ := Finset.mem_erase.mp hq_mem
        obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hq_er2
        have hq_prime := Nat.prime_of_mem_primeFactors hqn
        have hq_ge3 : 3 ≤ q := by have := hq_prime.two_le; omega
        have hq_pos : 0 < n.factorization q :=
          Nat.Prime.factorization_pos_of_dvd hq_prime hpos.ne' (Nat.dvd_of_mem_primeFactors hqn)
        have hqf_ge3 : 3 ≤ q ^ n.factorization q :=
          le_trans hq_ge3 (by simpa using Nat.pow_le_pow_right hq_prime.pos hq_pos)
        have her2_eq : n.primeFactors.erase 2 = insert 5 {q} := by
          rw [← hq_eq, Finset.insert_erase h5mem]
        have h5neq : (5 : ℕ) ∉ ({q} : Finset ℕ) := by simp [Ne.symm hq5]
        rw [her2_eq, Finset.prod_insert h5neq, Finset.prod_singleton, hv2] at hsplit hodd_prod
        norm_num at hsplit hodd_prod
        set A := 5 ^ n.factorization 5
        set B := q ^ n.factorization q
        have heq1 : 5 * ((1 + A) * (1 + B)) = 8 * (A * B) := by linarith [hsplit, hodd_prod]
        obtain ⟨hA5, hB3⟩ := eq_5_3_of_prod h5e_ge5 hqf_ge3 heq1
        right; left; rw [← hodd_prod, hA5, hB3]; norm_num
      · exfalso
        have hsub2 : ((n.primeFactors.erase 2).erase 5).card = 2 := by
          rw [Finset.card_erase_of_mem h5mem, hc3]
        obtain ⟨q, r, hqr_ne, hqr_eq⟩ := Finset.card_eq_two.mp hsub2
        have hq_mem : q ∈ (n.primeFactors.erase 2).erase 5 := by rw [hqr_eq]; simp
        have hr_mem : r ∈ (n.primeFactors.erase 2).erase 5 := by rw [hqr_eq]; simp
        obtain ⟨hq5, hq_er2⟩ := Finset.mem_erase.mp hq_mem
        obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hq_er2
        obtain ⟨hr5, hr_er2⟩ := Finset.mem_erase.mp hr_mem
        obtain ⟨hr2, hrn⟩ := Finset.mem_erase.mp hr_er2
        have hq_prime := Nat.prime_of_mem_primeFactors hqn
        have hr_prime := Nat.prime_of_mem_primeFactors hrn
        have hq_pos : 0 < n.factorization q :=
          Nat.Prime.factorization_pos_of_dvd hq_prime hpos.ne' (Nat.dvd_of_mem_primeFactors hqn)
        have hr_pos : 0 < n.factorization r :=
          Nat.Prime.factorization_pos_of_dvd hr_prime hpos.ne' (Nat.dvd_of_mem_primeFactors hrn)
        have hnoF : ∀ p ∈ n.primeFactors, ¬ (p % 4 = 3 ∧ Odd (n.factorization p)) := by
          intro p hpn hbad
          have hpF : p ∈ n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p)) :=
            Finset.mem_filter.mpr ⟨hpn, hbad⟩
          have hposF : 1 ≤ (n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card :=
            Finset.card_pos.mpr ⟨p, hpF⟩
          omega
        set A := 5 ^ n.factorization 5
        set Q := q ^ n.factorization q
        set R := r ^ n.factorization r
        have hQ9 : 9 ≤ Q := pow_prime_ge_of_not_mod4_odd hq_prime hq2 hq5 hq_pos (hnoF q hqn)
        have hR9 : 9 ≤ R := pow_prime_ge_of_not_mod4_odd hr_prime hr2 hr5 hr_pos (hnoF r hrn)
        have hQR_ne : Q ≠ R := by
          intro hEq
          have hq_dvd_R : q ∣ R := hEq ▸ dvd_pow_self q hq_pos.ne'
          have hq_dvd_r : q ∣ r := hq_prime.dvd_of_dvd_pow hq_dvd_R
          exact hqr_ne ((Nat.prime_dvd_prime_iff_eq hq_prime hr_prime).mp hq_dvd_r)
        have hmax13 : 13 ≤ Q ∨ 13 ≤ R := by
          by_cases hQ9eq : Q = 9
          · right
            exact pow_prime_ne_nine_ge_thirteen hr_prime hr2 hr5 hr_pos (hnoF r hrn)
              (fun h => hQR_ne (hQ9eq.trans h.symm))
          · left
            exact pow_prime_ne_nine_ge_thirteen hq_prime hq2 hq5 hq_pos (hnoF q hqn) hQ9eq
        have her2_eq : n.primeFactors.erase 2 = insert 5 (insert q {r}) := by
          rw [← hqr_eq, Finset.insert_erase h5mem]
        have h5nin : (5 : ℕ) ∉ insert q ({r} : Finset ℕ) := by simp [Ne.symm hq5, Ne.symm hr5]
        have hqnin : q ∉ ({r} : Finset ℕ) := by simp [hqr_ne]
        rw [her2_eq, Finset.prod_insert h5nin, Finset.prod_insert hqnin, Finset.prod_singleton, hv2]
          at hsplit hodd_prod
        norm_num at hsplit hodd_prod
        change 5 * ((1 + A) * ((1 + Q) * (1 + R))) = 2 * n at hsplit
        change 4 * (A * (Q * R)) = n at hodd_prod
        have heq1 : 5 * ((1 + A) * ((1 + Q) * (1 + R))) = 8 * (A * (Q * R)) := by
          linarith [hsplit, hodd_prod]
        exact no_sol_3odd h5e_ge5 hQ9 hR9 hmax13 heq1
  exact ⟨hmod4, hmod3, hsmall⟩
