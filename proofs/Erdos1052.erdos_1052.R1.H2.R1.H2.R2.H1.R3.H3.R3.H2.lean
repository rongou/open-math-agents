import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3_H3_R3
import Mathlib

-- Shortened from the merged proof by @quenzburn (unused declarations removed); the mathematics is @quenzburn's. AI-assisted (Claude Code).

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R3.H3.R3.H2
-- Credit: @quenzburn


open Finset

namespace T3

lemma mod3 (p e : ℕ) : (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  have key : ∀ k, (1 + p ^ k) % 3 = (1 + (p % 3) ^ k % 3) % 3 := by
    intro k; rw [Nat.add_mod, Nat.pow_mod]
  have h4 : ∀ k, 4 ^ k % 3 = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, k, rfl⟩
    rw [Nat.dvd_iff_mod_eq_zero, key, hp, pow_succ, pow_mul]
    norm_num [Nat.mul_mod, h4]
  · rintro (hp | ⟨hp, k, rfl⟩) <;> rw [Nat.dvd_iff_mod_eq_zero, key, hp]
    · simp
    · rw [← two_mul, pow_mul]; norm_num [h4]

lemma card_mod3 (P : Finset ℕ) (e : ℕ → ℕ) :
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  rw [Nat.factorization_prod (fun p _ => by omega), Finset.sum_apply', card_eq_sum_ones, sum_filter]
  apply sum_le_sum
  intro p _
  split_ifs with h
  · exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by omega)).1 ((mod3 p (e p)).1 h)
  · exact Nat.zero_le _

open Finset

end T3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3_H3_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3_H3_R3.H2
  exact T3.card_mod3
