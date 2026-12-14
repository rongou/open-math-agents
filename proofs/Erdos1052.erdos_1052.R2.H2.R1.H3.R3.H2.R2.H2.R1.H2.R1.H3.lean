import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H2_R1
import Mathlib

/-! Proof of the 2-adic valuation accounting bound |S| + |S_{3 mod 4}| + omega(c) <= a + 1. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H2_R1.H3 := by
  classical
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H2_R1.H3
  dsimp only
  intro c hc
  repeat intro _
  refine ⟨0, ?_⟩
  intro a S ha5 hS4 hm2 hm3 hSp heq hobs
  exfalso
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  change ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b at hSp
  change u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) at heq
  change (a + 1 < S.card + (S.filter (fun p => p % 4 = 3)).card + c.primeFactors.card) at hobs
  have hcpos : 0 < c := hc.pos
  have hbpos : 0 < b := Nat.mul_pos (by positivity) hcpos
  have h2b : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  let w : ℕ → ℕ := fun p => if p % 4 = 3 then 2 else 1
  have hsum_w : ∑ p ∈ S, w p = S.card + (S.filter (fun p => p % 4 = 3)).card := by
    have h1 : ∀ p ∈ S, w p = 1 + if p % 4 = 3 then 1 else 0 := by
      intro p _; dsimp only [w]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
  have hdvd_S : 2 ^ (∑ p ∈ S, w p) ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpp : p.Prime := (hSp p hp).1
    have hp2 : p ≠ 2 := fun h => (hSp p hp).2 (h ▸ h2b)
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
    dsimp only [w]
    split_ifs with h34
    · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]; omega
    · rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega
  have hc_sub : c.primeFactors ⊆ b.primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left c (2 ^ a)) hbpos.ne'
  have hdvd_u : 2 ^ c.primeFactors.card ∣ u := by
    have hsub_dvd : ∏ q ∈ c.primeFactors, (1 + q ^ b.factorization q) ∣ u :=
      Finset.prod_dvd_prod_of_subset c.primeFactors b.primeFactors (fun q => 1 + q ^ b.factorization q) hc_sub
    have h2_each : ∀ q ∈ c.primeFactors, 2 ∣ 1 + q ^ b.factorization q := by
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ c := Nat.dvd_of_mem_primeFactors hq
      have hq2 : q ≠ 2 := by
        intro h2; rw [h2] at hqd; obtain ⟨k, hk⟩ := hc; omega
      have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two hq2)
      rw [Nat.dvd_iff_mod_eq_zero]
      have hpowmod : (q ^ b.factorization q) % 2 = 1 := by rw [Nat.pow_mod, hq_odd]; norm_num
      omega
    have h2c : 2 ^ c.primeFactors.card ∣ ∏ q ∈ c.primeFactors, (1 + q ^ b.factorization q) := by
      simpa [Finset.prod_const] using Finset.prod_dvd_prod_of_dvd (fun _ => (2 : ℕ)) (fun q => 1 + q ^ b.factorization q) h2_each
    exact h2c.trans hsub_dvd
  have hdvd_lhs : 2 ^ (c.primeFactors.card + ∑ p ∈ S, w p) ∣ (2 * b) * ∏ p ∈ S, p := by
    rw [← heq, pow_add]
    exact mul_dvd_mul hdvd_u hdvd_S
  have hprodS_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hSp p hp).1.pos)
  have hprodS_odd : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro h2
    obtain ⟨p, hpS, hp2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h2
    have hpeq : p = 2 := ((hSp p hpS).1.dvd_iff_eq (by decide)).mp hp2
    exact (hSp p hpS).2 (hpeq ▸ h2b)
  have hc_n2 : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have hrhs_ne : (2 * b) * ∏ p ∈ S, p ≠ 0 := by positivity
  have hle_val : c.primeFactors.card + ∑ p ∈ S, w p ≤ ((2 * b) * ∏ p ∈ S, p).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hrhs_ne).mp hdvd_lhs
  have hval_rhs : ((2 * b) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (by positivity) hprodS_pos.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hprodS_odd, add_zero,
        Nat.factorization_mul (by norm_num) hbpos.ne', Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
    dsimp only [b]
    rw [Nat.factorization_mul (by positivity) hcpos.ne', Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd hc_n2, add_zero, add_comm]
  rw [hsum_w, hval_rhs] at hle_val
  omega
