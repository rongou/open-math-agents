import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R2
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R1.H1.R2.H2`

Proves that every unitary perfect number is even and admits an odd prime divisor.
-/

open Finset

private lemma prod_primeFactors_pow_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

private lemma prod_primeFactors_pow_add_one_eq_two_mul {n : ℕ}
    (hup : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  have hn_pos : 0 < n := hup.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hsum_prop : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d = n := hup.1
  have hn_not_mem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum_all : ∑ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d = 2 * n := by
    rw [sum_insert hn_not_mem, hsum_prop]
    ring
  rw [← hsum_all]
  have hprod_expand :
      ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) =
        ∑ S ∈ n.primeFactors.powerset, ∏ p ∈ S, p ^ n.factorization p := by
    have h := Finset.prod_add (fun p => p ^ n.factorization p) (fun _ => (1 : ℕ)) n.primeFactors
    simpa only [Finset.prod_const_one, mul_one] using h
  rw [hprod_expand]
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p ^ n.factorization p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hS
    have hSsub : S ⊆ n.primeFactors := mem_powerset.mp hS
    set d := ∏ p ∈ S, p ^ n.factorization p
    set e := ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p
    have hde : d * e = n := by
      have h1 : (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) *
          (∏ p ∈ S, p ^ n.factorization p) = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_sdiff hSsub
      rw [mul_comm, h1]
      exact prod_primeFactors_pow_eq_self hn_ne
    have hd_pos : 0 < d := by
      refine Finset.prod_pos fun p hp => ?_
      exact pow_pos (Nat.prime_of_mem_primeFactors (hSsub hp)).pos _
    have hd_dvd : d ∣ n := ⟨e, hde.symm⟩
    have hdiv_eq : n / d = e := by
      rw [← hde, Nat.mul_div_cancel_left _ hd_pos]
    have hcop : d.Coprime e := by
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (hSsub hp)
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
      have hpq : p ≠ q := fun h => (mem_sdiff.mp hq).2 (h ▸ hp)
      exact ((Nat.coprime_primes hp_pr hq_pr).mpr hpq).pow _ _
    have hd_le : d ≤ n := Nat.le_of_dvd hn_pos hd_dvd
    by_cases hdn : d = n
    · rw [hdn]; exact mem_insert_self _ _
    · apply mem_insert_of_mem
      rw [Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico]
      refine ⟨⟨hd_pos, lt_of_le_of_ne hd_le hdn⟩, hd_dvd, ?_⟩
      rwa [hdiv_eq]
  · intro S₁ hS₁ S₂ hS₂ hEq
    have hsub₁ : S₁ ⊆ n.primeFactors := mem_powerset.mp hS₁
    have hsub₂ : S₂ ⊆ n.primeFactors := mem_powerset.mp hS₂
    have hmem_sub : ∀ {A B : Finset ℕ}, A ⊆ n.primeFactors → B ⊆ n.primeFactors →
        (∏ p ∈ A, p ^ n.factorization p) = (∏ p ∈ B, p ^ n.factorization p) → A ⊆ B := by
      intro A B hA hB heq p hpA
      have hp_mem : p ∈ n.primeFactors := hA hpA
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_fac_pos : 0 < n.factorization p :=
        hp_pr.factorization_pos_of_dvd hn_ne (Nat.dvd_of_mem_primeFactors hp_mem)
      have hp_dvd_pow : p ∣ p ^ n.factorization p := dvd_pow_self p hp_fac_pos.ne'
      have hp_dvd_prod : p ∣ ∏ q ∈ B, q ^ n.factorization q := by
        rw [← heq]
        exact dvd_trans hp_dvd_pow (Finset.dvd_prod_of_mem _ hpA)
      obtain ⟨q, hqB, hpq_pow⟩ := hp_pr.prime.exists_mem_finset_dvd hp_dvd_prod
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hB hqB)
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp (hp_pr.dvd_of_dvd_pow hpq_pow)
      rwa [hpq]
    exact Finset.Subset.antisymm (hmem_sub hsub₁ hsub₂ hEq) (hmem_sub hsub₂ hsub₁ hEq.symm)
  · intro d hd
    have hd_props : 0 < d ∧ d ∣ n ∧ d.Coprime (n / d) := by
      rcases mem_insert.mp hd with hdn | hd'
      · rw [hdn]; exact ⟨hn_pos, dvd_refl n, by simp [Nat.div_self hn_pos]⟩
      · rw [Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico] at hd'
        exact ⟨hd'.1.1, hd'.2.1, hd'.2.2⟩
    rcases hd_props with ⟨hd_pos, hd_dvd, hd_cop⟩
    refine ⟨d.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono hd_dvd hn_ne), ?_⟩
    have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hnd_ne : n / d ≠ 0 := by
        intro h0
        have := Nat.mul_div_cancel' hd_dvd
        rw [h0, mul_zero] at this
        exact hn_ne this.symm
      have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
      have hnot_dvd : ¬ p ∣ n / d := by
        intro hpd
        have h1 : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hp_dvd_d hpd
        rw [hd_cop.gcd_eq_one] at h1
        exact hp_pr.not_dvd_one h1
      have hzero : (n / d).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_dvd
      conv_lhs => rw [hmul]
      rw [Nat.factorization_mul hd_pos.ne' hnd_ne, Finsupp.add_apply, hzero, add_zero]
    calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
        = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl fun p hp => by rw [hfac_eq p hp]
      _ = d := prod_primeFactors_pow_eq_self hd_pos.ne'


private lemma two_dvd_and_odd_prime_of_isUnitaryPerfect {n : ℕ}
    (hup : Erdos1052.IsUnitaryPerfect n) :
    2 ∣ n ∧ ∃ p ∈ n.primeFactors, p ≠ 2 := by
  have heuler := prod_primeFactors_pow_add_one_eq_two_mul hup
  have hn_pos : 0 < n := hup.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have h2_dvd : 2 ∣ n := by
    by_contra hodd
    have hall_odd : ∀ p ∈ n.primeFactors, p ≠ 2 := by
      intro p hp h2
      subst h2
      exact hodd (Nat.dvd_of_mem_primeFactors hp)
    have hall_even : ∀ p ∈ n.primeFactors, 2 ∣ p ^ n.factorization p + 1 := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_odd : Odd p := hp_pr.odd_of_ne_two (hall_odd p hp)
      obtain ⟨k, hk⟩ := hp_odd.pow
      exact ⟨k + 1, by rw [hk]; ring⟩
    rcases lt_trichotomy n.primeFactors.card 1 with hlt | heq | hgt
    · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt)
      have hn1 : n = 1 := by
        have := prod_primeFactors_pow_eq_self hn_ne
        rw [hempty, Finset.prod_empty] at this
        exact this.symm
      rw [hempty, Finset.prod_empty, hn1] at heuler
      omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp heq
      have hfac_n : p ^ n.factorization p = n := by
        have := prod_primeFactors_pow_eq_self hn_ne
        rwa [hp_eq, Finset.prod_singleton] at this
      rw [hp_eq, Finset.prod_singleton, hfac_n] at heuler
      have hn_eq1 : n = 1 := by omega
      rw [hn_eq1] at hp_eq
      simp at hp_eq
    · obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp hgt
      have hsub : ({p₁, p₂} : Finset ℕ) ⊆ n.primeFactors := by
        intro q hq
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      have hdvd_pair : (p₁ ^ n.factorization p₁ + 1) * (p₂ ^ n.factorization p₂ + 1) ∣ 2 * n := by
        rw [← heuler]
        have hpr := Finset.prod_dvd_prod_of_subset ({p₁, p₂} : Finset ℕ) n.primeFactors
          (fun p => p ^ n.factorization p + 1) hsub
        rwa [Finset.prod_pair hne] at hpr
      have h4_dvd : 4 ∣ 2 * n := by
        have h21 := hall_even p₁ hp₁
        have h22 := hall_even p₂ hp₂
        have h4 : 2 * 2 ∣ (p₁ ^ n.factorization p₁ + 1) * (p₂ ^ n.factorization p₂ + 1) :=
          mul_dvd_mul h21 h22
        exact dvd_trans h4 hdvd_pair
      obtain ⟨k, hk⟩ := h4_dvd
      exact hodd ⟨k, by omega⟩
  refine ⟨h2_dvd, ?_⟩
  by_contra hno_odd
  push Not at hno_odd
  have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, hn_ne⟩
  have hpf_eq : n.primeFactors = {2} := by
    ext p
    simp only [mem_singleton]
    exact ⟨hno_odd p, fun h => h ▸ h2_mem⟩
  have hn_pow : 2 ^ n.factorization 2 = n := by
    have := prod_primeFactors_pow_eq_self hn_ne
    rwa [hpf_eq, Finset.prod_singleton] at this
  rw [hpf_eq, Finset.prod_singleton, hn_pow] at heuler
  have hn1 : n = 1 := by omega
  rw [hn1] at h2_dvd
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R2.H2 := by
  intro n hup
  exact two_dvd_and_odd_prime_of_isUnitaryPerfect hup
