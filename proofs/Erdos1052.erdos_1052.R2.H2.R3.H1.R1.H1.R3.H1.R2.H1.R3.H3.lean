-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R3.H3 states the same proposition as OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R3.H3,
-- solved in proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R1.H2.R3.H3.lean (LTS a6d343a). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R1.H2.R3.H3.lean (via LTS Wiki)

/-
Core factorization follows the merged Apache-2.0 reduction:
https://github.com/lefttosolve2/open-math-agents/blob/6aa9652305db2d0190d0e6c2362086e15a3de9e0/reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.lean
This proof is released under Apache-2.0.
-/

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R3

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R3.H3 := by
  intro c a S hc ha hS heq
  classical
  have ha0 : a ≠ 0 := by omega
  have hcmod : c % 2 = 1 := Nat.odd_iff.mp hc
  have hc0 : c ≠ 0 := by omega
  have h2c : ¬ 2 ∣ c := by
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  have hcval : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  have hpow0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero hpow0 hc0
  have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
  have h2b : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left h2pow c
  have hp2 : ∀ p ∈ S, p ≠ 2 := by
    intro p hp h
    exact (hS p hp).2 (h ▸ h2b)
  have hpodd : ∀ p ∈ S, Odd p := fun p hp =>
    (hS p hp).1.odd_of_ne_two (hp2 p hp)
  have hpzero : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).1.ne_zero
  have hpval : ∀ p ∈ S, p.factorization 2 = 0 := by
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hmod := Nat.odd_iff.mp (hpodd p hp)
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have hq2 : ∀ q ∈ c.primeFactors, q ≠ 2 := by
    intro q hq he
    exact h2c (he ▸ Nat.dvd_of_mem_primeFactors hq)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul hpow0 hc0,
      Nat.primeFactors_prime_pow ha0 Nat.prime_two]
    simp
  have h2not : 2 ∉ c.primeFactors := by
    intro h
    exact h2c (Nat.dvd_of_mem_primeFactors h)
  have hbval : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul hpow0 hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same, hcval, Nat.add_zero]
  have hqval : ∀ q ∈ c.primeFactors,
      (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    simp [Nat.factorization_mul hpow0 hc0, Nat.prime_two.factorization_pow, hq2 q hq]
  have hseedval : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hd' := Nat.mod_eq_zero_of_dvd hd
    have hpowmod := Nat.mod_eq_zero_of_dvd h2pow
    omega
  have huval :
      (∏ p ∈ (2 ^ a * c).primeFactors,
        (1 + p ^ (2 ^ a * c).factorization p)).factorization 2 =
      ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 := by
    rw [Nat.factorization_prod_apply (fun _ _ => by omega), hpf,
      Finset.sum_insert h2not, hbval, hseedval, zero_add]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hqval q hq]
  have hP0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hpzero
  have hV0 : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hU0 : (∏ p ∈ (2 ^ a * c).primeFactors,
      (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hPval : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod_apply hpzero]
    exact Finset.sum_eq_zero hpval
  have hbalance := congrArg (fun n : ℕ => n.factorization 2) heq
  rw [Nat.factorization_mul hU0 hV0, Finsupp.add_apply,
    huval, Nat.factorization_prod_apply (fun _ _ => by omega),
    Nat.factorization_mul (mul_ne_zero (by decide) hb0) hP0,
    Finsupp.add_apply, hPval,
    Nat.factorization_mul (by decide) hb0, Finsupp.add_apply, hbval,
    Nat.prime_two.factorization_self] at hbalance
  have heq2 : (∑ p ∈ S, (1 + p).factorization 2) +
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) = a + 1 := by
    omega
  refine ⟨heq2, ?_⟩
  have hSbound : S.card + (S.filter (fun p => p % 4 = 3)).card ≤
      ∑ p ∈ S, (1 + p).factorization 2 := by
    have hterm : ∀ p ∈ S,
        1 + (if p % 4 = 3 then 1 else 0) ≤ (1 + p).factorization 2 := by
      intro p hp
      have hodd := Nat.odd_iff.mp (hpodd p hp)
      by_cases hm : p % 4 = 3
      · simp only [hm, if_true]
        apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
        norm_num
        exact Nat.dvd_of_mod_eq_zero (by omega)
      · simp only [hm, if_false, add_zero]
        apply (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp
        exact Nat.dvd_of_mod_eq_zero (by omega)
    have h := Finset.sum_le_sum hterm
    simpa [Finset.sum_add_distrib, Finset.sum_boole] using h
  have hcBound : c.primeFactors.card ≤
      ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 := by
    calc
      c.primeFactors.card = ∑ _q ∈ c.primeFactors, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro q hq
        apply (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp
        have hodd : Odd q :=
          (Nat.prime_of_mem_primeFactors hq).odd_of_ne_two (hq2 q hq)
        have hpmod : (q ^ c.factorization q) % 2 = 1 := Nat.odd_iff.mp hodd.pow
        exact Nat.dvd_of_mod_eq_zero (by omega)
  omega
