import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R2
import Mathlib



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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R2.H3 := by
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
