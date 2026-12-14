import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2
import Mathlib

-- Source step: Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R2.H1
-- Source proof: proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R2.H1.lean (Git blob fdb6bf28335fe76746becfb6a324a0740ce954ce)
-- Target step: Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R2.H1
-- Normalized body SHA-256: 79e5a7805f1f38de552934b34380f4d25105b163a8b5e2dba0844d6d18284199
-- Corpus commit: 0b255468236cc12885629528c3dc5ada1aa75e68
-- Elaborate against the pinned OMA environment to confirm definitional equality.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R2.H1.lean (via LTS Wiki)
namespace _oma_reuse_8babe8adc1ea91c380cfff93

-- perfect_iff, prod_mul adapted from reductions/Erdos1052.erdos_1052.R2.H2.R18.lean by @adammcarter / R18 author
open OMA.R_Erdos1052_erdos_1052_R2

private theorem perfect_iff' {n : ℕ} (hn : 0 < n) : Erdos1052.IsUnitaryPerfect n ↔ (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n := by
  rw [← sum_udiv_eq_prod hn.ne', sum_udiv_eq_sum_proper_add hn.ne']
  change ((_ = n) ∧ 0 < n) ↔ _ = _
  omega

private theorem prod_mul' {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (cop : a.Coprime b) :
    (∏ p ∈ (a*b).primeFactors, (1 + p ^ (a*b).factorization p)) = (∏ p ∈ a.primeFactors, (1 + p ^ a.factorization p)) * (∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)) := by
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union cop.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have h := Finset.disjoint_left.mp cop.disjoint_primeFactors hp
    have nd : ¬ p ∣ b := fun d => h (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,d,hb⟩)
    simp [Nat.factorization_mul ha hb,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd]
  · apply Finset.prod_congr rfl
    intro p hp
    have h := Finset.disjoint_left.mp cop.symm.disjoint_primeFactors hp
    have nd : ¬ p ∣ a := fun d => h (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,d,ha⟩)
    simp [Nat.factorization_mul ha hb,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd]

private theorem prod_pow' {p k : ℕ} (pp : p.Prime) (hk : k ≠ 0) :
    (∏ q ∈ (p^k).primeFactors, (1 + q ^ (p^k).factorization q)) = 1+p^k := by
  simp [Nat.primeFactors_pow p hk,pp.primeFactors,pp.factorization_pow]

private theorem _oma_reuse_source : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro n hn
  have hn0 : 0 < n := hn.2
  have hprod := (perfect_iff' hn0).1 hn
  have ha : n.factorization 2 ≠ 0 := by
    intro h0
    have hnd : ¬ 2 ∣ n := fun hd => by
      have := (Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0.ne' hd)
      omega
    have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by rintro rfl; exact hnd hpn
      have hodd : Odd p := hpp.eq_two_or_odd'.resolve_left hp2
      rw [add_comm]; exact (hodd.pow).add_one.two_dvd
    have h1 : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      have := Finset.prod_dvd_prod_of_dvd (s := n.primeFactors) (fun _ => 2)
        (fun p => 1 + p ^ n.factorization p) hev
      simpa using this
    rw [hprod] at h1
    have hcop : Nat.Coprime (2 ^ n.primeFactors.card) n :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega)))
    have h2 : 2 ^ n.primeFactors.card ∣ 2 := by
      have : 2 ^ n.primeFactors.card ∣ 2 * n := h1
      exact hcop.dvd_of_dvd_mul_right this
    have hc1 : n.primeFactors.card ≤ 1 := by
      have := Nat.le_of_dvd (by norm_num) h2
      by_contra hc
      push_neg at hc
      have : 2 ^ 2 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hc
      omega
    interval_cases hk : n.primeFactors.card
    · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at hk
      rcases hk with h | h
      · omega
      · subst h; simp at hprod
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hk
      have hnp : n = p ^ n.factorization p := by
        have := Nat.factorization_prod_pow_eq_self hn0.ne'
        rw [Finsupp.prod, Nat.support_factorization, hp] at this
        simpa using this.symm
      rw [hp, Finset.prod_singleton] at hprod
      have : 1 + n = 2 * n := by rw [← hnp] at hprod; exact hprod
      have hn1 : n = 1 := by omega
      subst hn1
      simp at hp
  set a := n.factorization 2 with ha_def
  have hm0 : n / 2 ^ a ≠ 0 := by
    have := Nat.ordCompl_pos 2 hn0.ne'
    exact (this).ne'
  have hsplit : 2 ^ a * (n / 2 ^ a) = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hcop : Nat.Coprime (2 ^ a) (n / 2 ^ a) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl Nat.prime_two hn0.ne')
  have hP := hprod
  rw [← hsplit, prod_mul' (by positivity) hm0 hcop, prod_pow' Nat.prime_two ha] at hP
  have hodd : Odd (1 + 2 ^ a) := by
    have : Even (2 ^ a) := (Nat.even_pow.mpr ⟨even_two, ha⟩)
    exact this.one_add
  have hcop2 : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) := by
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_two_right.mpr hodd)
  have hd : 1 + 2 ^ a ∣ n / 2 ^ a := by
    have h1 : 1 + 2 ^ a ∣ 2 ^ (a + 1) * (n / 2 ^ a) := by
      obtain ⟨Pm, hPm⟩ : ∃ Pm, (1 + 2 ^ a) * Pm = 2 * (2 ^ a * (n / 2 ^ a)) := ⟨_, hP⟩
      exact ⟨Pm, by rw [pow_succ]; linarith⟩
    exact hcop2.dvd_of_dvd_mul_left h1
  refine ⟨hd, ?_⟩
  intro r hr hrd
  have hrm : r ∣ n := (hrd.trans hd).trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hrd)
  exact Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrm, (Nat.pos_iff_ne_zero.mp hn0)⟩⟩

end _oma_reuse_8babe8adc1ea91c380cfff93

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2.H1 := by
  exact _oma_reuse_8babe8adc1ea91c380cfff93._oma_reuse_source
