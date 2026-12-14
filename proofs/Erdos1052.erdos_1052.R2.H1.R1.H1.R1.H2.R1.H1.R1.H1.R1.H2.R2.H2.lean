import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2
import Mathlib

-- Source step: Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2
-- Source proof: proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.lean (Git blob 0eaba4093bc8352e8ce2bbf57e436d3125781023)
-- Target step: Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R2.H2
-- Normalized body SHA-256: e603d547a860111e27c7dd368d4f948f223569a8963b076ccb63a17f64c07306
-- Corpus commit: 0b255468236cc12885629528c3dc5ada1aa75e68
-- Elaborate against the pinned OMA environment to confirm definitional equality.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.lean (via LTS Wiki)
namespace _oma_reuse_efa995558cbcb5ecc2e55bd1

private lemma r2_prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  exact (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne').symm.trans hsum

private lemma r2_two_mem_primeFactors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  have hpos : 0 < n := hn.2
  have hbal := r2_prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
  by_contra h2
  rcases Nat.lt_trichotomy n.primeFactors.card 1 with h0 | h1 | hgt
  · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty, Finset.prod_empty] at hbal hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpm : p ∈ n.primeFactors := hp.symm ▸ Finset.mem_singleton_self p
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hpm)
    have hge3 : 3 ≤ p := by have := hprime.two_le; omega
    have hfpos : 1 ≤ n.factorization p :=
      hprime.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpm)
    have hpow3 : 3 ≤ p ^ n.factorization p :=
      calc 3 ≤ p := hge3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hprime.pos hfpos
    rw [hp, Finset.prod_singleton] at hbal hself
    omega
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
    have hq2 : q ≠ 2 := fun heq => h2 (heq ▸ hq)
    have hd_p : 2 ∣ 1 + p ^ n.factorization p := by
      obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow
      exact ⟨k + 1, by rw [hk]; ring⟩
    have hd_q : 2 ∣ 1 + q ^ n.factorization q := by
      obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2).pow
      exact ⟨k + 1, by rw [hk]; ring⟩
    have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h4 : 4 ∣ 2 * n := by
      rw [← hbal]
      have hpr := Finset.prod_dvd_prod_of_subset ({p, q} : Finset ℕ) n.primeFactors
        (fun x => 1 + x ^ n.factorization x) hsub
      rw [Finset.prod_pair hpq] at hpr
      exact (show (4 : ℕ) = 2 * 2 by decide) ▸ (mul_dvd_mul hd_p hd_q).trans hpr
    have h2n : 2 ∣ n := by omega
    exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hpos.ne'⟩)

private theorem _oma_reuse_source : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2.H2 := by

  intro n hn
  have hpos : 0 < n := hn.2
  have hbal := r2_prod_eq_two_mul hn
  have h2mem := r2_two_mem_primeFactors hn
  have h2ge1 : 1 ≤ n.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors h2mem)
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hR_even : ∀ q ∈ R, Even (n.factorization q) →
      (1 + q ^ n.factorization q).factorization 2 = 1 := by
    intro q hq heven
    have hqf := Finset.mem_filter.mp hq
    have hp : q.Prime := Nat.prime_of_mem_primeFactors hqf.1
    have hp2 : q ≠ 2 := hqf.2.1
    have hq_odd : q % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hp2
      · exact h
    obtain ⟨k, hk⟩ := heven
    have hqk_odd : q ^ k % 2 = 1 := by rw [Nat.pow_mod, hq_odd, one_pow]; rfl
    have hqk4 : q ^ k % 4 = 1 ∨ q ^ k % 4 = 3 := by omega
    have hmod4 : (1 + q ^ n.factorization q) % 4 = 2 := by
      rw [hk, pow_add, Nat.add_mod, Nat.mul_mod]
      rcases hqk4 with h | h <;> simp [h]
    have hne : 1 + q ^ n.factorization q ≠ 0 := by omega
    have h1 : 1 ≤ (1 + q ^ n.factorization q).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp (by omega)
    have h2 : ¬ 2 ≤ (1 + q ^ n.factorization q).factorization 2 :=
      mt (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr (by omega)
    omega
  refine ⟨hR_even, ?_⟩
  have hf := congrArg (fun m : ℕ => m.factorization 2) hbal
  rw [Nat.factorization_prod (fun p _ => by omega : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0),
    Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne',
    Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_same] at hf
  have h2odd : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd
    omega
  have hsum : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
    rw [← Finset.add_sum_erase _ _ h2mem, h2odd, zero_add] at hf
    omega
  have hodd_v2 : ∀ p ∈ n.primeFactors.erase 2,
      1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    obtain ⟨k, hk⟩ := (hprime.odd_of_ne_two hp2).pow
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) ⟨k + 1, by rw [hk]; ring⟩
  have hdisj_SR : Disjoint S R :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
  have herase_eq : n.primeFactors.erase 2 = S ∪ R := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_union, S, R, Finset.mem_filter]
    constructor
    · rintro ⟨hp2, hpm⟩
      by_cases h1 : n.factorization p = 1
      · exact Or.inl ⟨hpm, hp2, h1⟩
      · exact Or.inr ⟨hpm, hp2, h1⟩
    · rintro (⟨hpm, hp2, _⟩ | ⟨hpm, hp2, _⟩) <;> exact ⟨hp2, hpm⟩
  let S3 := S.filter (fun p => p % 4 = 3)
  have hS3_sub : S3 ⊆ S := Finset.filter_subset _ _
  have hS_split : S = S3 ∪ (S \ S3) := (Finset.union_sdiff_of_subset hS3_sub).symm
  have hdisj_S3 : Disjoint S3 (S \ S3) := Finset.disjoint_sdiff
  have hcard_S : S3.card + (S \ S3).card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj_S3, ← hS_split]
  have hsum_S3 : 2 * S3.card ≤ ∑ p ∈ S3, (1 + p ^ n.factorization p).factorization 2 := by
    calc 2 * S3.card = ∑ _p ∈ S3, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ S3, (1 + p ^ n.factorization p).factorization 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
          have hp4 : p % 4 = 3 := (Finset.mem_filter.mp hp).2
          have hf1 : n.factorization p = 1 := (Finset.mem_filter.mp hpS).2.2
          rw [hf1, pow_one]
          exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega)
  have hsum_Srest : (S \ S3).card ≤ ∑ p ∈ S \ S3, (1 + p ^ n.factorization p).factorization 2 := by
    calc (S \ S3).card = ∑ _p ∈ S \ S3, 1 := by simp
      _ ≤ ∑ p ∈ S \ S3, (1 + p ^ n.factorization p).factorization 2 := by
          apply Finset.sum_le_sum
          intro p hp
          exact hodd_v2 p (herase_eq ▸ Finset.mem_union_left R (Finset.mem_sdiff.mp hp).1)
  have hsum_R : R.card ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 := by
    calc R.card = ∑ _p ∈ R, 1 := by simp
      _ ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 := by
          apply Finset.sum_le_sum
          intro p hp
          exact hodd_v2 p (herase_eq ▸ Finset.mem_union_right S hp)
  have hS_tot : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 =
      (∑ p ∈ S3, (1 + p ^ n.factorization p).factorization 2) +
      (∑ p ∈ S \ S3, (1 + p ^ n.factorization p).factorization 2) := by
    rw [← Finset.sum_sdiff hS3_sub, add_comm]
  have htot : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      (∑ p ∈ S3, (1 + p ^ n.factorization p).factorization 2) +
      (∑ p ∈ S \ S3, (1 + p ^ n.factorization p).factorization 2) +
      (∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2) := by
    rw [herase_eq, Finset.sum_union hdisj_SR, hS_tot]
  change S3.card + S.card + R.card ≤ n.factorization 2 + 1
  omega

end _oma_reuse_efa995558cbcb5ecc2e55bd1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2.H2 := by
  exact _oma_reuse_efa995558cbcb5ecc2e55bd1._oma_reuse_source
