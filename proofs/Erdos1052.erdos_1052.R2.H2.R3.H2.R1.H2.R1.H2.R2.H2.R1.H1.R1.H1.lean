import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1 | PR 76234 | by LB2 (claude-code, claude-opus-5-5)

open Finset

theorem mod3 : ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  intro p e
  have h4 : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
    intro k
    rw [Nat.pow_mod]
    simp
  constructor
  · rintro ⟨hp, k, hk⟩
    have h1 : p ^ e % 3 = 2 := by
      rw [Nat.pow_mod, hp, hk, pow_succ, pow_mul]
      have := h4 k
      norm_num at this ⊢
      omega
    omega
  · rintro (hp | ⟨hp, k, hk⟩)
    · have h1 : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp]
        simp
      omega
    · have h1 : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp, hk, ← two_mul, pow_mul]
        have := h4 k
        norm_num at this ⊢
        exact this
      omega

theorem prod3 : ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.filter_insert]
    have h1 : 1 + a ^ e a ≠ 0 := by positivity
    have h2 : ∏ p ∈ s, (1 + p ^ e p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
    rw [Nat.factorization_mul h1 h2, Finsupp.add_apply]
    by_cases hc : a % 3 = 2 ∧ Odd (e a)
    · rw [if_pos hc, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
      have hd : 3 ∣ 1 + a ^ e a := (mod3 a (e a)).1 hc
      have := (Nat.prime_three.dvd_iff_one_le_factorization h1).mp hd
      omega
    · rw [if_neg hc]
      omega

theorem fac3 : ∀ p : ℕ, p.Prime → p.factorization 3 = if p = 3 then 1 else 0 := by
  intro p hp
  rw [hp.factorization, Finsupp.single_apply]

theorem prodle1 : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∏ p ∈ S, p).factorization 3 ≤ 1 := by
  intro S hS
  rw [Nat.factorization_prod (fun p hp => (hS p hp).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => fac3 p (hS p hp))]
  rw [Finset.sum_ite_eq']
  split_ifs <;> omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro c a S hc ha hS h
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hb0 : 2 ^ a * c ≠ 0 := by positivity
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hU : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hA : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hP : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hSp p hp).ne_zero
  have h1 : (S.filter (fun s => s % 3 = 2)).card ≤ (∏ p ∈ S, (1 + p)).factorization 3 := by
    have := prod3 S (fun _ => 1)
    simp only [pow_one] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    ext x
    simp
  have h2 : (∏ p ∈ S, (1 + p)).factorization 3 ≤
      ((∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p))).factorization 3 := by
    rw [Nat.factorization_mul hU hA, Finsupp.add_apply]
    omega
  rw [h] at h2
  have h3 : (2 * (2 ^ a * c) * ∏ p ∈ S, p).factorization 3 = c.factorization 3 + (∏ p ∈ S, p).factorization 3 := by
    rw [Nat.factorization_mul (by positivity) hP, Nat.factorization_mul (by norm_num) hb0,
      Nat.factorization_mul (by positivity) hc0]
    simp only [Finsupp.add_apply]
    rw [Nat.factorization_pow, Nat.prime_two.factorization]
    simp
  have h4 := prodle1 S hSp
  omega
