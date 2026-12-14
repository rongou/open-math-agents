import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R3
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R3.H2.lean (via LTS Wiki)
import Mathlib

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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R3.H2 := by

  intro n hn
  have hpos : 0 < n := hn.2
  have hbal_all := r2_prod_eq_two_mul hn
  have h2mem := r2_two_mem_primeFactors hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ q ∈ R, q ^ n.factorization q
  let b := 2 ^ n.factorization 2 * c
  let u := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
  have hrad : (∏ q ∈ R, q) ^ 2 ≤ c := by
    rw [← Finset.prod_pow]
    apply Finset.prod_le_prod'
    intro q hq
    have hqf := Finset.mem_filter.mp hq
    have hp : q.Prime := Nat.prime_of_mem_primeFactors hqf.1
    have hge1 : 1 ≤ n.factorization q := hp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hqf.1)
    exact Nat.pow_le_pow_right hp.pos (by have := hqf.2.2; omega)
  have hdisj : Disjoint R S := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2.2
  have herase_eq : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_union, R, S, Finset.mem_filter]
    constructor
    · rintro ⟨hp2, hpm⟩
      by_cases h1 : n.factorization p = 1
      · exact Or.inr ⟨hpm, hp2, h1⟩
      · exact Or.inl ⟨hpm, hp2, h1⟩
    · rintro (⟨hpm, hp2, _⟩ | ⟨hpm, hp2, _⟩) <;> exact ⟨hp2, hpm⟩
  have hS_pow : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hS_add : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (1 + p) :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hn_eq : n = b * (∏ p ∈ S, p) := by
    have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
    rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem,
      herase_eq, Finset.prod_union hdisj, hS_pow, ← mul_assoc] at hself
    exact hself.symm
  have hbal : u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) := by
    have h1 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = u * (∏ p ∈ S, (1 + p)) := by
      rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem,
        herase_eq, Finset.prod_union hdisj, hS_add, ← mul_assoc]
    calc u * (∏ p ∈ S, (1 + p)) = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := h1.symm
      _ = 2 * n := hbal_all
      _ = 2 * (b * (∏ p ∈ S, p)) := by rw [hn_eq]
      _ = (2 * b) * (∏ p ∈ S, p) := (mul_assoc 2 b _).symm
  have hu_pos : (0 : ℚ) < (u : ℚ) := by
    have : 0 < u := mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)
    exact_mod_cast this
  have hS_pos : ∀ p ∈ S, (0 : ℚ) < (p : ℚ) := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hprodS_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := Finset.prod_pos hS_pos
  have hratio : (2 * (b : ℚ)) / (u : ℚ) = ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := by
    have hprod_id : ∏ p ∈ S, (1 + (p : ℚ)⁻¹) =
        (∏ p ∈ S, ((1 : ℚ) + (p : ℚ))) / (∏ p ∈ S, (p : ℚ)) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp0 : (p : ℚ) ≠ 0 := (hS_pos p hp).ne'
      field_simp [hp0]
      ring
    rw [hprod_id, div_eq_div_iff hu_pos.ne' hprodS_pos.ne']
    have hbal_q : (u : ℚ) * (∏ p ∈ S, ((1 : ℚ) + (p : ℚ))) =
        (2 * (b : ℚ)) * (∏ p ∈ S, (p : ℚ)) := by
      have h0 : ((u * (∏ p ∈ S, (1 + p)) : ℕ) : ℚ) = (((2 * b) * (∏ p ∈ S, p) : ℕ) : ℚ) := by
        exact_mod_cast hbal
      push_cast at h0
      exact h0
    linarith
  exact ⟨hrad, hratio⟩
